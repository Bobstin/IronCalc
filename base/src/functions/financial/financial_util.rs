use crate::expressions::token::Error;

// Here we use some numerical routines to solve for some functions:
// RATE, IRR, XIRR
// We use a combination of heuristics, bisection and Newton-Raphson
// If you want to improve on this methods you probably would want to find failing tests first

// From Microsoft docs:
// https://support.microsoft.com/en-us/office/rate-function-9f665657-4a7e-4bb7-a030-83fc59e748ce
// Returns the interest rate per period of an annuity.
// RATE is calculated by iteration (using Newton-Raphson) and can have zero or more solutions.
// If the successive results of RATE do not converge to within 0.0000001 after 20 iterations,
// RATE returns the #NUM! error value.
// NOTE: We need a better algorithm here
pub(crate) fn compute_rate(
    pv: f64,
    fv: f64,
    nper: f64,
    pmt: f64,
    annuity_type: i32,
    guess: f64,
) -> Result<f64, (Error, String)> {
    let mut rate = guess;
    // Excel _claims_ to do 20 iterations, but that will have tests failing
    let max_iterations = 50;
    let eps = 0.0000001;
    let annuity_type = annuity_type as f64;
    if guess <= -1.0 {
        return Err((Error::VALUE, "Rate initial guess must be > -1".to_string()));
    }
    for _ in 1..=max_iterations {
        let t = (1.0 + rate).powf(nper - 1.0);
        let tt = t * (1.0 + rate);
        let f = pv * tt + pmt * (1.0 + rate * annuity_type) * (tt - 1.0) / rate + fv;
        let f_prime = pv * nper * t - pmt * (tt - 1.0) / (rate * rate)
            + pmt * (1.0 + rate * annuity_type) * t * nper / rate;
        let new_rate = rate - f / f_prime;
        if new_rate <= -1.0 {
            return Err((Error::NUM, "Failed to converge".to_string()));
        }
        if (new_rate - rate).abs() < eps {
            return Ok(new_rate);
        }
        rate = new_rate;
    }
    Err((Error::NUM, "Failed to converge".to_string()))
}

pub(crate) fn compute_npv(rate: f64, values: &[f64]) -> Result<f64, (Error, String)> {
    let mut npv = 0.0;
    for (i, item) in values.iter().enumerate() {
        npv += item / (1.0 + rate).powi(i as i32 + 1)
    }
    Ok(npv)
}

// Tries to solve npv(r, values) = 0 for r given values
// Uses a bit of heuristics:
// * First tries Newton-Raphson around the guess
// * Failing that uses bisection and bracketing
// * If that fails (no root found of the interval) uses Newton-Raphson around the edges
// Values for x1, x2 and the guess for N-R are fine tuned using heuristics
pub(crate) fn compute_irr(values: &[f64], guess: f64) -> Result<f64, (Error, String)> {
    if guess <= -1.0 {
        return Err((Error::VALUE, "Rate initial guess must be > -1".to_string()));
    }
    // The values cannot be all positive or all negative
    if values.iter().all(|&x| x >= 0.0) || values.iter().all(|&x| x <= 0.0) {
        return Err((Error::NUM, "Failed to converge".to_string()));
    }
    if let Ok(f) = compute_irr_newton_raphson(values, guess) {
        return Ok(f);
    };
    // We try bisection
    let max_iterations = 50;
    let eps = 1e-10;
    let x1 = -0.99999;
    let x2 = 100.0;
    let f1 = compute_npv(x1, values)?;
    let f2 = compute_npv(x2, values)?;
    if f1 * f2 > 0.0 {
        // The root is not within the limits or there are two roots
        // We try Newton-Raphson a bit above the upper limit and a bit below the lower limit
        if let Ok(f) = compute_irr_newton_raphson(values, 200.0) {
            return Ok(f);
        };
        if let Ok(f) = compute_irr_newton_raphson(values, -2.0) {
            return Ok(f);
        };
        return Err((Error::NUM, "Failed to converge".to_string()));
    }
    let (mut rtb, mut dx) = if f1 < 0.0 {
        (x1, x2 - x1)
    } else {
        (x2, x1 - x2)
    };
    for _ in 1..max_iterations {
        dx *= 0.5;
        let x_mid = rtb + dx;
        let f_mid = compute_npv(x_mid, values)?;
        if f_mid <= 0.0 {
            rtb = x_mid;
        }
        if f_mid.abs() < eps || dx.abs() < eps {
            return Ok(x_mid);
        }
    }

    Err((Error::NUM, "Failed to converge".to_string()))
}

fn compute_npv_prime(rate: f64, values: &[f64]) -> Result<f64, (Error, String)> {
    let mut npv = 0.0;
    for (i, item) in values.iter().enumerate() {
        npv += -item * (i as f64 + 1.0) / (1.0 + rate).powi(i as i32 + 2)
    }
    if npv.is_infinite() || npv.is_nan() {
        return Err((Error::NUM, "NaN".to_string()));
    }
    Ok(npv)
}

fn compute_irr_newton_raphson(values: &[f64], guess: f64) -> Result<f64, (Error, String)> {
    let mut irr = guess;
    let max_iterations = 50;
    let eps = 1e-8;
    for _ in 1..=max_iterations {
        let f = compute_npv(irr, values)?;
        let f_prime = compute_npv_prime(irr, values)?;
        let new_irr = irr - f / f_prime;
        if (new_irr - irr).abs() < eps {
            // A rate <= -1 is outside the valid domain (it is a root of the NPV
            // polynomial but not a real IRR). Reject it so the caller falls back
            // to bisection, which finds the economically meaningful root.
            if new_irr <= -1.0 {
                return Err((Error::NUM, "converged to invalid rate".to_string()));
            }
            return Ok(new_irr);
        }
        irr = new_irr;
    }
    Err((Error::NUM, "Failed to converge".to_string()))
}

// Formula is:
//  $$\sum_{i=1}^n\frac{v_i}{(1+r)^{\frac{(d_j-d_1)}{365}}}$$
// where $v_i$ is the ith-1 value and $d_i$ is the ith-1 date

/// Precomputed XNPV terms for a fixed (values, dates) series: the leading value
/// `v0` and, for each subsequent cash flow, its value paired with the constant
/// time exponent `t_i = (d_i - d_0) / 365`.
///
/// XIRR evaluates XNPV (and its derivative) at many rates over the *same*
/// series — up to ~10^5 times per grid-scan fallback. The exponents `t_i` do
/// not depend on the rate, so hoisting them out of the per-rate loop turns a
/// repeated `(d_i - d_0) / 365` (and the surrounding indexing) into a single
/// precomputation. Arithmetic per evaluation is otherwise unchanged, so results
/// are bit-for-bit identical to the previous inline form.
struct XnpvCurve {
    v0: f64,
    /// (value, time_exponent) for i = 1..n
    terms: Vec<(f64, f64)>,
}

impl XnpvCurve {
    fn new(values: &[f64], dates: &[f64]) -> Self {
        let d0 = dates[0];
        let terms = values
            .iter()
            .zip(dates.iter())
            .skip(1)
            .map(|(&vi, &di)| (vi, (di - d0) / 365.0))
            .collect();
        XnpvCurve {
            v0: values[0],
            terms,
        }
    }

    // Each term needs `(1+rate)^t`. Computing that as `exp(t * ln(1+rate))`
    // lets us pay a single `ln(1+rate)` per rate and then only an `exp` per
    // term, instead of a full `powf` per term (`powf` internally does both a
    // log and an exp). Over a ~10^5-point grid scan of a 700+ flow series this
    // is the dominant XIRR cost. `(1+rate)^t == exp(t*ln(1+rate))` for the
    // positive `1+rate` the solver operates on, differing only at the ~1 ULP
    // level; verified to leave every value in the reference workbook unchanged.
    // When `1+rate <= 0` the pow form yielded NaN/inf and errored — `ln` of a
    // non-positive base is NaN and propagates to the same error, so the
    // infinite/NaN guard below preserves that behavior.

    /// XNPV at `rate`.
    fn value(&self, rate: f64) -> Result<f64, (Error, String)> {
        let ln_base = (1.0 + rate).ln();
        let mut xnpv = self.v0;
        for &(vi, ti) in &self.terms {
            xnpv += vi / (ti * ln_base).exp();
        }
        if xnpv.is_infinite() || xnpv.is_nan() {
            return Err((Error::NUM, "NaN".to_string()));
        }
        Ok(xnpv)
    }

    /// d(XNPV)/d(rate) at `rate`.
    fn prime(&self, rate: f64) -> Result<f64, (Error, String)> {
        let ln_base = (1.0 + rate).ln();
        let mut xnpv = 0.0;
        for &(vi, ti) in &self.terms {
            let power = ((ti + 1.0) * ln_base).exp();
            xnpv -= vi * ti / power;
        }
        if xnpv.is_infinite() || xnpv.is_nan() {
            return Err((Error::NUM, "NaN".to_string()));
        }
        Ok(xnpv)
    }
}

pub(crate) fn compute_xnpv(
    rate: f64,
    values: &[f64],
    dates: &[f64],
) -> Result<f64, (Error, String)> {
    XnpvCurve::new(values, dates).value(rate)
}

impl XnpvCurve {
    fn newton_raphson(&self, guess: f64) -> Result<f64, (Error, String)> {
        let mut xirr = guess;
        let max_iterations = 100;
        let eps = 1e-7;
        for _ in 1..=max_iterations {
            let f = self.value(xirr)?;
            let f_prime = self.prime(xirr)?;
            let new_xirr = xirr - f / f_prime;
            if (new_xirr - xirr).abs() < eps {
                return Ok(new_xirr);
            }
            xirr = new_xirr;
        }
        Err((Error::NUM, "Failed to converge".to_string()))
    }

    /// Fallback 1: restart Newton-Raphson from a spread of seeds across the
    /// feasible rate range, collect every root reached, and return the one
    /// nearest `guess`. Returns `None` if no seed converges.
    ///
    /// The seeds span `(-1, +1)` at 0.01 spacing (the same net LibreOffice uses);
    /// combined with Newton's local convergence this reaches the roots that a
    /// single fixed-guess start misses, while being far cheaper than the grid
    /// scan. Nearest-to-guess selection matches Excel's multi-root behavior.
    fn seed_scan_nearest(&self, guess: f64) -> Option<f64> {
        let mut best: Option<f64> = None;
        for i in 0..199 {
            let seed = -0.99 + 0.01 * i as f64;
            if let Ok(root) = self.newton_raphson(seed) {
                match best {
                    Some(b) if (b - guess).abs() <= (root - guess).abs() => {}
                    _ => best = Some(root),
                }
            }
        }
        best
    }

    /// Fallback 2: exhaustive uniform grid scan. Sample XNPV over `grid`, bracket
    /// every sign change, bisect each to a root, and return the root nearest
    /// `guess`. Used only when the seed scan finds nothing. Points where XNPV
    /// overflows near the `-1` pole are skipped so they never fabricate a
    /// spurious sign change.
    fn grid_scan_nearest(&self, guess: f64, grid: XirrGrid) -> Result<f64, (Error, String)> {
        let eps = 1e-9;
        let XirrGrid { x_lo, x_hi, steps } = grid;
        let dx = (x_hi - x_lo) / steps as f64;

        let mut best: Option<f64> = None;
        let consider = |root: f64, best: &mut Option<f64>| match *best {
            Some(b) if (b - guess).abs() <= (root - guess).abs() => {}
            _ => *best = Some(root),
        };

        let mut prev_x = x_lo;
        let mut prev_f = self.value(prev_x).ok();
        for k in 1..=steps {
            let x = x_lo + dx * k as f64;
            let f = self.value(x).ok();
            if let (Some(pf), Some(cf)) = (prev_f, f) {
                if pf == 0.0 {
                    consider(prev_x, &mut best);
                } else if pf * cf < 0.0 {
                    // Bisect within [prev_x, x].
                    let (mut lo, mut hi, mut f_lo) = (prev_x, x, pf);
                    for _ in 0..100 {
                        let mid = 0.5 * (lo + hi);
                        let f_mid = self.value(mid)?;
                        if f_mid.abs() < eps || (hi - lo).abs() < eps {
                            break;
                        }
                        if f_lo * f_mid < 0.0 {
                            hi = mid;
                        } else {
                            lo = mid;
                            f_lo = f_mid;
                        }
                    }
                    consider(0.5 * (lo + hi), &mut best);
                }
            }
            prev_x = x;
            prev_f = f;
        }

        match best {
            Some(root) => Ok(root),
            None => Err((Error::NUM, "Failed to converge".to_string())),
        }
    }
}

// NOTES:
// 1. If the cash-flows (value[i] for i > 0) are always of the same sign, the function is monotonous
// 3. Say (d_max, v_max) are the pair where d_max is the largest date,
//    then if v_max and v_0 have different signs, it's guaranteed there is a zero
// The algorithm needs to be improved but it works so far in all practical cases

/// Configuration for XIRR's grid-scan fallback (used only when Newton-Raphson
/// from the caller's guess fails to converge).
///
/// The scan samples XNPV on a uniform grid `[x_lo, x_hi]` of `steps`
/// subintervals, brackets every sign change, and bisects to a root. The
/// defaults span just above the `-1` pole out to a high rate at ~0.001 spacing;
/// they are tuned to resolve the narrow, steep roots that arbitrary workbooks
/// can produce and should be left alone unless the caller knows its cash-flow
/// domain. A narrower range or coarser grid is faster but can miss or misplace
/// roots, so overriding is opt-in.
#[derive(Clone, Copy, Debug)]
pub(crate) struct XirrGrid {
    /// Lowest rate sampled (just above the `-1` singularity by default).
    pub x_lo: f64,
    /// Highest rate sampled.
    pub x_hi: f64,
    /// Number of subintervals; grid spacing is `(x_hi - x_lo) / steps`.
    pub steps: i64,
}

impl Default for XirrGrid {
    fn default() -> Self {
        // These values define the out-of-the-box XIRR behavior; changing them
        // changes results for workbooks that hit the fallback. See the struct
        // docs before tuning.
        XirrGrid {
            x_lo: -0.999_999,
            x_hi: 100.0,
            steps: 101_000, // ~0.001 spacing
        }
    }
}

pub(crate) fn compute_xirr(
    values: &[f64],
    dates: &[f64],
    guess: f64,
) -> Result<f64, (Error, String)> {
    compute_xirr_with_grid(values, dates, guess, XirrGrid::default())
}

/// XIRR with an explicit fallback-grid configuration. `compute_xirr` is the
/// same call with `XirrGrid::default()`.
pub(crate) fn compute_xirr_with_grid(
    values: &[f64],
    dates: &[f64],
    guess: f64,
    grid: XirrGrid,
) -> Result<f64, (Error, String)> {
    if guess <= -1.0 {
        return Err((Error::VALUE, "Rate initial guess must be > -1".to_string()));
    }
    // The values cannot be all positive or all negative
    if values.iter().all(|&x| x >= 0.0) || values.iter().all(|&x| x <= 0.0) {
        return Err((Error::NUM, "Failed to converge".to_string()));
    }
    // Build the XNPV curve once: XIRR evaluates it at many rates below, and the
    // per-cash-flow time exponents are constant across all of them.
    let curve = XnpvCurve::new(values, dates);

    // Primary: Newton-Raphson from the caller's guess. Converges in a handful of
    // iterations for the overwhelming majority of cash-flow series.
    if let Ok(f) = curve.newton_raphson(guess) {
        return Ok(f);
    }

    // Fallback 1 — seed scan. Newton from a fixed guess wanders when the XNPV
    // curve is nearly flat over most of the rate axis and plunges steeply through
    // zero in a narrow band. Restart Newton from a spread of seeds, collect every
    // root reached, and return the one nearest the guess (Excel reports the root
    // its iteration from `guess` lands on when several exist). This is the same
    // strategy LibreOffice uses and resolves essentially all real-world series at
    // a fraction of the cost of the exhaustive grid scan below.
    if let Some(root) = curve.seed_scan_nearest(guess) {
        return Ok(root);
    }

    // Fallback 2 — exhaustive grid scan (rare). For a root so narrow that no seed
    // in fallback 1 lands in its basin, sample XNPV on a fine uniform grid,
    // bracket every sign change, bisect each to a root, and again take the root
    // nearest the guess. Grid bounds/resolution are configurable via `XirrGrid`.
    curve.grid_scan_nearest(guess, grid)
}

#[cfg(test)]
mod xirr_grid_tests {
    use super::{compute_xirr, compute_xirr_with_grid, XirrGrid, XnpvCurve};

    #[test]
    fn default_grid_values_are_unchanged() {
        // Pin the documented defaults so a change is a conscious decision.
        let g = XirrGrid::default();
        assert_eq!(g.x_lo, -0.999_999);
        assert_eq!(g.x_hi, 100.0);
        assert_eq!(g.steps, 101_000);
    }

    #[test]
    fn compute_xirr_equals_explicit_default_grid() {
        // The public entry point is exactly the default-grid call.
        let values = vec![500.0, -2000.0, 1800.0];
        let dates = vec![45000.0, 45365.0, 45730.0];
        let guess = 0.1;
        assert_eq!(
            compute_xirr(&values, &dates, guess),
            compute_xirr_with_grid(&values, &dates, guess, XirrGrid::default()),
        );
    }

    // The grid config is threaded into the last-resort grid scan. Test that scan
    // directly (fallback 1, the seed scan, otherwise resolves these roots first):
    // a grid restricted to deeply negative rates cannot bracket a positive root,
    // whereas the default grid can — proving the parameter is honored, not
    // ignored in favor of a hardcoded range.
    #[test]
    fn grid_bounds_are_honored() {
        // Two roots (~0.25 and ~4.0); both positive.
        let values = vec![-4000.0, 25000.0, -25000.0];
        let dates = vec![45000.0, 45365.0, 45730.0];
        let curve = XnpvCurve::new(&values, &dates);
        let guess = 0.1;

        let default = curve.grid_scan_nearest(guess, XirrGrid::default());
        assert!(default.is_ok(), "default grid should find a root: {default:?}");

        let degenerate = XirrGrid {
            x_lo: -0.999_999,
            x_hi: -0.9,
            steps: 10,
        };
        let narrow = curve.grid_scan_nearest(guess, degenerate);
        assert!(
            narrow.is_err(),
            "a grid excluding the roots must find none, got {narrow:?}"
        );
    }

    // The seed scan (fallback 1) returns the root nearest the guess among the
    // roots its seeds reach — not merely the first seed to converge. For a
    // two-root series (~0.25 and ~4.0) with guess 0.1, it must pick ~0.25.
    //
    // Note the far root (~4.0) is reached in normal use by the *primary*
    // Newton-from-guess step (see `xirr_multiple_roots_returns_nearest_to_guess`,
    // which drives it through the public entry with guess 3.0), or by the grid
    // scan; the seed spread itself covers (-0.99, +0.99).
    #[test]
    fn seed_scan_selects_nearest_reachable_root() {
        let values = vec![-4000.0, 25000.0, -25000.0];
        let dates = vec![45000.0, 45365.0, 45730.0];
        let curve = XnpvCurve::new(&values, &dates);
        let near = curve.seed_scan_nearest(0.1).expect("a root");
        assert!((near - 0.25).abs() < 0.01, "expected ~0.25, got {near}");
    }
}
