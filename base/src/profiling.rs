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
        pub total: Duration,
    }

    #[derive(Default)]
    pub(super) struct Profiler {
        /// Ordered list of phase timings (name, duration). Insertion order kept
        /// so the report reads top-to-bottom in evaluation order.
        pub phases: Vec<(&'static str, Duration)>,
        /// Per-function call count + cumulative (inclusive) time. Keyed by the
        /// function's `Debug` name. The key string is allocated only the first
        /// time a given function is seen, not per call.
        pub functions: HashMap<String, Stat>,
    }

    thread_local! {
        static PROFILER: RefCell<Profiler> = RefCell::new(Profiler::default());
    }

    pub fn reset() {
        PROFILER.with(|p| *p.borrow_mut() = Profiler::default());
    }

    /// Record a completed phase.
    pub fn record_phase(name: &'static str, elapsed: Duration) {
        PROFILER.with(|p| p.borrow_mut().phases.push((name, elapsed)));
    }

    /// Record one function invocation under the given name.
    fn record_function(name: &str, elapsed: Duration) {
        PROFILER.with(|p| {
            let mut prof = p.borrow_mut();
            if let Some(stat) = prof.functions.get_mut(name) {
                stat.calls += 1;
                stat.total += elapsed;
            } else {
                prof.functions.insert(
                    name.to_owned(),
                    Stat {
                        calls: 1,
                        total: elapsed,
                    },
                );
            }
        });
    }

    /// Time `f` and record it under the name produced by `name_fn`.
    ///
    /// `name_fn` is only invoked when profiling is compiled in, so the caller's
    /// name-formatting cost (e.g. `format!("{:?}", kind)`) is never paid in a
    /// non-profiling build. Records *inclusive* time — a function that calls
    /// other functions counts their time too. This is intentional: it surfaces
    /// wrappers like `IFERROR` that dominate by covering everything beneath.
    pub fn time_fn<T>(name_fn: impl FnOnce() -> String, f: impl FnOnce() -> T) -> T {
        let name = name_fn();
        let start = Instant::now();
        let out = f();
        record_function(&name, start.elapsed());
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

            // Functions, sorted by cumulative time descending.
            out.push_str("\nFunctions (by cumulative time):\n");
            out.push_str(&format!(
                "  {:<18} {:>12} {:>12} {:>14}\n",
                "function", "calls", "total(s)", "us/call"
            ));
            let mut rows: Vec<(&String, &Stat)> = prof.functions.iter().collect();
            rows.sort_by(|a, b| b.1.total.cmp(&a.1.total));
            for (name, stat) in rows {
                let total_s = stat.total.as_secs_f64();
                let us_per = if stat.calls > 0 {
                    stat.total.as_micros() as f64 / stat.calls as f64
                } else {
                    0.0
                };
                out.push_str(&format!(
                    "  {:<18} {:>12} {:>12.3} {:>14.2}\n",
                    name, stat.calls, total_s, us_per
                ));
            }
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
