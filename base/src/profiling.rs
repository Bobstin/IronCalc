//! Lightweight evaluation profiler.
//!
//! Gated behind the `profiling` cargo feature so it has **zero cost** when the
//! feature is off — every public entry point compiles to an empty inline body
//! and the timing state does not exist.
//!
//! When enabled it records:
//! * wall-clock time spent in named *phases* of [`crate::model::Model::evaluate`]
//!   (spill collection, spill ordering, the main all-cells pass, conditional
//!   formatting), and
//! * per-worksheet-function call counts and cumulative time, gathered at the
//!   [`crate::functions`] dispatch point.
//!
//! Timing is not available on `wasm32` (no `std::time::Instant`), so the
//! feature is a no-op there as well.
//!
//! # Usage from Rust
//! ```ignore
//! ironcalc_base::profiling::reset();
//! model.evaluate();
//! println!("{}", ironcalc_base::profiling::report());
//! ```

#[cfg(all(feature = "profiling", not(target_arch = "wasm32")))]
mod imp {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::time::{Duration, Instant};

    #[derive(Default, Clone, Copy)]
    pub(super) struct Stat {
        pub calls: u64,
        /// Inclusive time: this call plus everything it called (nested
        /// `evaluate_function` invocations). Overlaps across the call stack, so
        /// the column can exceed wall clock.
        pub total: Duration,
        /// Exclusive (self) time: inclusive minus the time spent in nested
        /// `time_fn` calls. Sums (across all functions) to roughly the real
        /// wall-clock time spent in function bodies.
        pub self_time: Duration,
    }

    /// One active `time_fn` frame on the call stack. Accumulates the inclusive
    /// time of its direct children so we can subtract it on exit.
    struct Frame {
        start: Instant,
        children: Duration,
    }

    #[derive(Default)]
    pub(super) struct Profiler {
        /// Ordered list of phase timings (name, duration). Insertion order kept
        /// so the report reads top-to-bottom in evaluation order.
        pub phases: Vec<(&'static str, Duration)>,
        /// Per-function call count + inclusive/exclusive time. Keyed by the
        /// function's `Debug` name. The key string is allocated only the first
        /// time a given function is seen, not per call.
        pub functions: HashMap<String, Stat>,
    }

    thread_local! {
        static PROFILER: RefCell<Profiler> = RefCell::new(Profiler::default());
        /// Stack of currently-executing timed frames (for self-time accounting).
        static STACK: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
    }

    pub fn reset() {
        PROFILER.with(|p| *p.borrow_mut() = Profiler::default());
        STACK.with(|s| s.borrow_mut().clear());
    }

    /// Record a completed phase.
    pub fn record_phase(name: &'static str, elapsed: Duration) {
        PROFILER.with(|p| p.borrow_mut().phases.push((name, elapsed)));
    }

    /// Record one function invocation under the given name.
    fn record_function(name: &str, inclusive: Duration, self_time: Duration) {
        PROFILER.with(|p| {
            let mut prof = p.borrow_mut();
            if let Some(stat) = prof.functions.get_mut(name) {
                stat.calls += 1;
                stat.total += inclusive;
                stat.self_time += self_time;
            } else {
                prof.functions.insert(
                    name.to_owned(),
                    Stat {
                        calls: 1,
                        total: inclusive,
                        self_time,
                    },
                );
            }
        });
    }

    /// Time `f` and record it under the name produced by `name_fn`.
    ///
    /// `name_fn` is only invoked when profiling is compiled in, so the caller's
    /// name-formatting cost (e.g. `format!("{:?}", kind)`) is never paid in a
    /// non-profiling build.
    ///
    /// Records both *inclusive* time (this call plus all nested calls) and
    /// *exclusive* / self time (inclusive minus nested `time_fn` calls). Self
    /// time is the honest "how expensive is this function's own body" number;
    /// inclusive time surfaces which call *trees* dominate.
    pub fn time_fn<T>(name_fn: impl FnOnce() -> String, f: impl FnOnce() -> T) -> T {
        let name = name_fn();

        // Push a fresh frame for this call.
        STACK.with(|s| {
            s.borrow_mut().push(Frame {
                start: Instant::now(),
                children: Duration::ZERO,
            })
        });

        let out = f();

        // Pop our frame, compute inclusive/self, and attribute our inclusive
        // time to the parent frame's children bucket.
        let (inclusive, self_time) = STACK.with(|s| {
            let mut stack = s.borrow_mut();
            let frame = stack.pop().expect("time_fn stack underflow");
            let inclusive = frame.start.elapsed();
            let self_time = inclusive.saturating_sub(frame.children);
            if let Some(parent) = stack.last_mut() {
                parent.children += inclusive;
            }
            (inclusive, self_time)
        });

        record_function(&name, inclusive, self_time);
        out
    }

    /// Time a closure and record it under `name` as a phase.
    pub fn phase<T>(name: &'static str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let out = f();
        record_phase(name, start.elapsed());
        out
    }

    /// A scoped phase timer. On drop it records its lifetime as a phase.
    /// Use when the timed region is a statement block (loops, early returns)
    /// that is awkward to wrap in a closure.
    pub struct PhaseTimer {
        name: &'static str,
        start: Instant,
    }

    impl PhaseTimer {
        #[inline]
        pub fn new(name: &'static str) -> Self {
            PhaseTimer {
                name,
                start: Instant::now(),
            }
        }
    }

    impl Drop for PhaseTimer {
        #[inline]
        fn drop(&mut self) {
            record_phase(self.name, self.start.elapsed());
        }
    }

    pub fn report() -> String {
        PROFILER.with(|p| {
            let prof = p.borrow();
            let mut out = String::new();
            out.push_str("=== IronCalc evaluation profile ===\n\n");

            // Phases
            out.push_str("Phases (wall clock):\n");
            let mut phase_total = Duration::ZERO;
            for (name, d) in &prof.phases {
                phase_total += *d;
                out.push_str(&format!("  {:<28} {:>10.3} s\n", name, d.as_secs_f64()));
            }
            out.push_str(&format!(
                "  {:<28} {:>10.3} s\n",
                "TOTAL (phases)",
                phase_total.as_secs_f64()
            ));

            // Functions, sorted by SELF (exclusive) time descending — the honest
            // "which function's own body is slow" ranking. `incl(s)` (inclusive)
            // is kept for context: it counts nested calls too and overlaps across
            // the call stack, so that column can exceed wall clock. `self(s)` does
            // not overlap; summed across functions it approximates wall clock.
            out.push_str("\nFunctions (by self/exclusive time):\n");
            let mut self_total = Duration::ZERO;
            for stat in prof.functions.values() {
                self_total += stat.self_time;
            }
            out.push_str(&format!(
                "  {:<18} {:>12} {:>12} {:>12} {:>14}\n",
                "function", "calls", "self(s)", "incl(s)", "self_us/call"
            ));
            let mut rows: Vec<(&String, &Stat)> = prof.functions.iter().collect();
            rows.sort_by(|a, b| b.1.self_time.cmp(&a.1.self_time));
            for (name, stat) in rows {
                let self_s = stat.self_time.as_secs_f64();
                let incl_s = stat.total.as_secs_f64();
                let us_per = if stat.calls > 0 {
                    stat.self_time.as_micros() as f64 / stat.calls as f64
                } else {
                    0.0
                };
                out.push_str(&format!(
                    "  {:<18} {:>12} {:>12.3} {:>12.3} {:>14.2}\n",
                    name, stat.calls, self_s, incl_s, us_per
                ));
            }
            out.push_str(&format!(
                "  {:<18} {:>12} {:>12.3}\n",
                "TOTAL (self)", "", self_total.as_secs_f64()
            ));
            out
        })
    }
}

// ----------------------------------------------------------------------------
// No-op shim when the feature is disabled (or on wasm). Everything inlines away.
// ----------------------------------------------------------------------------
#[cfg(not(all(feature = "profiling", not(target_arch = "wasm32"))))]
mod imp {
    #[inline(always)]
    pub fn reset() {}

    #[inline(always)]
    pub fn report() -> String {
        "profiling disabled (build with --features profiling)".to_string()
    }

    #[inline(always)]
    pub fn phase<T>(_name: &'static str, f: impl FnOnce() -> T) -> T {
        f()
    }

    #[inline(always)]
    pub fn time_fn<T>(_name_fn: impl FnOnce() -> String, f: impl FnOnce() -> T) -> T {
        f()
    }

    /// Zero-sized no-op phase timer.
    pub struct PhaseTimer;

    impl PhaseTimer {
        #[inline(always)]
        pub fn new(_name: &'static str) -> Self {
            PhaseTimer
        }
    }
}

pub use imp::{phase, report, reset, time_fn, PhaseTimer};
