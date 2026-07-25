use crate::constants::{LAST_COLUMN, LAST_ROW};
use crate::expressions::types::CellReferenceIndex;
use crate::expressions::token::is_english_error_string;
use crate::functions::util::{build_criteria, parse_date_criterion};
use crate::{
    calc_result::{CalcResult, Range},
    expressions::parser::{ArrayNode, Node},
    expressions::token::Error,
    model::{IfsBucket, IfsCacheKey, IfsGroups, IfsKeyPart, Model},
};
use std::collections::HashMap;

/// A compiled criterion predicate, as returned by `build_criteria`.
type Criterion<'c> = Box<dyn Fn(&CalcResult) -> bool + 'c>;

/// Folds one aggregate-range value into a bucket. Only numbers contribute to
/// sum/count/min/max (mirroring the original `run_ifs`, which applied its
/// closure only to `CalcResult::Number`); an error is recorded so a query that
/// lands on this bucket can surface it.
fn accumulate_ifs(bucket: &mut IfsBucket, value: &CalcResult) {
    match value {
        CalcResult::Number(n) => {
            if bucket.count == 0.0 {
                bucket.min = *n;
                bucket.max = *n;
            } else {
                bucket.min = bucket.min.min(*n);
                bucket.max = bucket.max.max(*n);
            }
            bucket.sum += *n;
            bucket.count += 1.0;
        }
        CalcResult::Error { error, .. } => {
            if bucket.error.is_none() {
                bucket.error = Some(error.clone());
            }
        }
        _ => {}
    }
}

/// Number of scanned rows at or above which the *IFS aggregation index is worth
/// building. Below this the one-shot scan is cheaper than hashing every row.
const IFS_INDEX_MIN_ROWS: i32 = 64;

/// Opt-in instrumentation counters for the *IFS path (set env `IRONCALC_TRACE`).
/// `FAST_HITS`  = calls served by an O(1) index lookup,
/// `INDEX_BUILDS` = number of times an index was materialized (should be tiny),
/// `SLOW_SCANS`  = calls that fell back to the exact per-row scan.
pub(crate) static IFS_FAST_HITS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static IFS_INDEX_BUILDS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static IFS_SLOW_SCANS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

#[inline]
fn ifs_trace_enabled() -> bool {
    std::env::var("IRONCALC_TRACE").is_ok()
}

/// Normalizes a *cell* value into a grouping-key part, mirroring the equality
/// semantics of `build_criteria`:
///   * numeric strings fold onto `Num` (so `"46192"` matches the number 46192),
///   * other strings are lower-cased (case-insensitive match),
///   * empty cells and errors are not indexable (they never satisfy an equality
///     criterion with a non-empty target), so they return `None`.
fn ifs_cell_key(value: &CalcResult) -> Option<IfsKeyPart> {
    match value {
        CalcResult::Number(f) => Some(IfsKeyPart::Num(f.to_bits())),
        CalcResult::String(s) => {
            if let Ok(f) = s.parse::<f64>() {
                Some(IfsKeyPart::Num(f.to_bits()))
            } else {
                let l = s.to_lowercase();
                if l.is_empty() {
                    None
                } else {
                    Some(IfsKeyPart::Str(l))
                }
            }
        }
        CalcResult::Boolean(b) => Some(IfsKeyPart::Bool(*b)),
        _ => None,
    }
}

/// Returns the grouping-key part for a *criterion target* when — and only when —
/// it is a plain equality criterion. Any comparison operator (`<`, `>`, `<=`,
/// `>=`, `<>`), wildcard (`*`, `?`), or error literal returns `None`, which
/// forces the caller onto the exact slow path. The accepted forms mirror the
/// `else` (equality) branch of `build_criteria`.
///
/// An *empty* criterion target (e.g. `SUMIFS(sum, rng, D$48)` where `D$48` is
/// blank) folds onto the numeric-zero key: `build_criteria` maps an empty
/// criterion to `result_is_equal_to_empty`, which matches exactly the cells a
/// `Number(0.0)` criterion would (`|value| < f64::EPSILON`) — and `ifs_cell_key`
/// keys those same cells as `Num(0.0)`. This keeps the common actuarial pattern
/// (thousands of SUMIFS over a 7.9k-row table whose lookup key is a blank header
/// cell) on the O(1) index instead of a full per-row scan. See the unit tests
/// `sumifs_empty_criterion_*` for the equivalence.
fn ifs_equality_key(value: &CalcResult, locale: &crate::locale::Locale) -> Option<IfsKeyPart> {
    match value {
        CalcResult::Number(f) => Some(IfsKeyPart::Num(f.to_bits())),
        CalcResult::EmptyCell | CalcResult::EmptyArg => Some(IfsKeyPart::Num(0.0f64.to_bits())),
        CalcResult::Boolean(b) => Some(IfsKeyPart::Bool(*b)),
        CalcResult::String(s) => {
            // Reject any comparison-operator prefix; those are not equality.
            if s.starts_with('<') || s.starts_with('>') {
                return None;
            }
            let v = s.strip_prefix('=').unwrap_or(s);
            if v.contains('*') || v.contains('?') {
                return None; // wildcard match, not exact equality
            }
            if is_english_error_string(v) {
                return None;
            }
            if let Ok(f) = v.parse::<f64>() {
                Some(IfsKeyPart::Num(f.to_bits()))
            } else if let Ok(b) = v.to_lowercase().parse::<bool>() {
                Some(IfsKeyPart::Bool(b))
            } else if let Some(f) = parse_date_criterion(v, locale) {
                Some(IfsKeyPart::Num(f.to_bits()))
            } else {
                let l = v.to_lowercase();
                if l.is_empty() {
                    None
                } else {
                    Some(IfsKeyPart::Str(l))
                }
            }
        }
        _ => None,
    }
}

/// Converts a single array element into the equivalent scalar `CalcResult`,
/// used to feed `build_criteria` from an inline-array criteria argument.
fn array_node_to_calc_result(node: &ArrayNode, cell: CellReferenceIndex) -> CalcResult {
    match node {
        ArrayNode::Number(n) => CalcResult::Number(*n),
        ArrayNode::Boolean(b) => CalcResult::Boolean(*b),
        ArrayNode::String(s) => CalcResult::String(s.clone()),
        ArrayNode::Error(e) => CalcResult::Error {
            error: e.clone(),
            origin: cell,
            message: "".to_string(),
        },
        ArrayNode::Empty => CalcResult::EmptyCell,
    }
}

impl<'a> Model<'a> {
    pub(crate) fn fn_countif(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        if args.len() == 2 {
            let arguments = vec![args[0].clone(), args[1].clone()];
            self.fn_countifs(&arguments, cell)
        } else {
            CalcResult::new_args_number_error(cell)
        }
    }

    /// AVERAGEIF(criteria_range, criteria, [average_range])
    /// if average_rage is missing then criteria_range will be used
    pub(crate) fn fn_averageif(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        if args.len() == 2 {
            let arguments = vec![args[0].clone(), args[0].clone(), args[1].clone()];
            self.fn_averageifs(&arguments, cell)
        } else if args.len() == 3 {
            let arguments = vec![args[2].clone(), args[0].clone(), args[1].clone()];
            self.fn_averageifs(&arguments, cell)
        } else {
            CalcResult::new_args_number_error(cell)
        }
    }

    // FIXME: This function shares a lot of code with apply_ifs. Can we merge them?
    pub(crate) fn fn_countifs(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        let args_count = args.len();
        if args_count < 2 || !args_count.is_multiple_of(2) {
            return CalcResult::new_args_number_error(cell);
        }

        let case_count = args_count / 2;
        // NB: this is a beautiful example of the borrow checker
        // The order of these two definitions cannot be swapped.
        let mut criteria = Vec::new();
        let mut fn_criteria = Vec::new();
        let ranges = &mut Vec::new();
        for case_index in 0..case_count {
            let criterion = self.evaluate_node_in_context(&args[case_index * 2 + 1], cell);
            criteria.push(criterion);
            // NB: We cannot do:
            // fn_criteria.push(build_criteria(&criterion));
            // because criterion doesn't live long enough
            let result = self.evaluate_node_in_context(&args[case_index * 2], cell);
            if result.is_error() {
                return result;
            }
            if let CalcResult::Range { left, right } = result {
                if left.sheet != right.sheet {
                    return CalcResult::new_error(
                        Error::VALUE,
                        cell,
                        "Ranges are in different sheets".to_string(),
                    );
                }
                // TODO test ranges are of the same size as sum_range
                ranges.push(Range { left, right });
            } else {
                return CalcResult::new_error(Error::VALUE, cell, "Expected a range".to_string());
            }
        }
        for criterion in criteria.iter() {
            fn_criteria.push(build_criteria(criterion, self.locale));
        }

        let mut total = 0.0;
        let first_range = &ranges[0];
        let left_row = first_range.left.row;
        let left_column = first_range.left.column;
        let right_row = first_range.right.row;
        let right_column = first_range.right.column;

        let dimension = match self.workbook.worksheet(first_range.left.sheet) {
            Ok(s) => s.dimension(),
            Err(_) => {
                return CalcResult::new_error(
                    Error::ERROR,
                    cell,
                    format!("Invalid worksheet index: '{}'", first_range.left.sheet),
                )
            }
        };
        let max_row = dimension.max_row;
        let max_column = dimension.max_column;

        let open_row = left_row == 1 && right_row == LAST_ROW;
        let open_column = left_column == 1 && right_column == LAST_COLUMN;

        for row in left_row..right_row + 1 {
            if open_row && row > max_row {
                // If the row is larger than the max row in the sheet then all cells are empty.
                // We compute it only once
                let mut is_true = true;
                for fn_criterion in fn_criteria.iter() {
                    if !fn_criterion(&CalcResult::EmptyCell) {
                        is_true = false;
                        break;
                    }
                }
                if is_true {
                    total += ((LAST_ROW - max_row) * (right_column - left_column + 1)) as f64;
                }
                break;
            }
            for column in left_column..right_column + 1 {
                if open_column && column > max_column {
                    // If the column is larger than the max column in the sheet then all cells are empty.
                    // We compute it only once
                    let mut is_true = true;
                    for fn_criterion in fn_criteria.iter() {
                        if !fn_criterion(&CalcResult::EmptyCell) {
                            is_true = false;
                            break;
                        }
                    }
                    if is_true {
                        total += (LAST_COLUMN - max_column) as f64;
                    }
                    break;
                }
                let mut is_true = true;
                for case_index in 0..case_count {
                    // We check if value in range n meets criterion n
                    let range = &ranges[case_index];
                    let fn_criterion = &fn_criteria[case_index];
                    let value = self.evaluate_cell(CellReferenceIndex {
                        sheet: range.left.sheet,
                        row: range.left.row + row - first_range.left.row,
                        column: range.left.column + column - first_range.left.column,
                    });
                    if !fn_criterion(&value) {
                        is_true = false;
                        break;
                    }
                }
                if is_true {
                    total += 1.0;
                }
            }
        }
        CalcResult::Number(total)
    }

    /// Aggregates the cells of the sum/aggregate range whose parallel criteria
    /// cells satisfy every criterion, returning sum/count/min/max in one pass.
    /// This is the shared engine behind SUMIFS, AVERAGEIFS, MINIFS and MAXIFS.
    ///
    /// When every criterion is a plain equality test and the scanned range is
    /// large, it builds (once) and reuses a grouping index so that repeated
    /// calls differing only in the criteria *values* are O(1) lookups instead
    /// of O(rows) scans. Otherwise it falls back to an exact per-row scan, which
    /// also covers comparison operators, wildcards and error propagation.
    pub(crate) fn ifs_aggregate(
        &mut self,
        args: &[Node],
        cell: CellReferenceIndex,
    ) -> Result<IfsBucket, CalcResult> {
        let args_count = args.len();
        if args_count < 3 || args_count.is_multiple_of(2) {
            return Err(CalcResult::new_args_number_error(cell));
        }
        let arg_0 = self.evaluate_node_in_context(&args[0], cell);
        if arg_0.is_error() {
            return Err(arg_0);
        }
        let sum_range = if let CalcResult::Range { left, right } = arg_0 {
            if left.sheet != right.sheet {
                return Err(CalcResult::new_error(
                    Error::VALUE,
                    cell,
                    "Ranges are in different sheets".to_string(),
                ));
            }
            Range { left, right }
        } else {
            return Err(CalcResult::new_error(
                Error::VALUE,
                cell,
                "Expected a range".to_string(),
            ));
        };

        let case_count = (args_count - 1) / 2;
        let mut criteria = Vec::new();
        let ranges = &mut Vec::new();
        for case_index in 1..=case_count {
            let criterion = self.evaluate_node_in_context(&args[case_index * 2], cell);
            // NB: criterion might be an error. That's ok
            criteria.push(criterion);
            let result = self.evaluate_node_in_context(&args[case_index * 2 - 1], cell);
            if result.is_error() {
                return Err(result);
            }
            if let CalcResult::Range { left, right } = result {
                if left.sheet != right.sheet {
                    return Err(CalcResult::new_error(
                        Error::VALUE,
                        cell,
                        "Ranges are in different sheets".to_string(),
                    ));
                }
                ranges.push(Range { left, right });
            } else {
                return Err(CalcResult::new_error(
                    Error::VALUE,
                    cell,
                    "Expected a range".to_string(),
                ));
            }
        }

        let (left_row, left_column, right_row, right_column) =
            self.resolve_ifs_bounds(&sum_range, cell)?;
        let bounds = (left_row, left_column, right_row, right_column);
        let n_rows = right_row - left_row + 1;

        // ---- Fast path: equality-only criteria over a large enough range. ----
        let mut query_key: Option<Vec<IfsKeyPart>> = Some(Vec::with_capacity(case_count));
        let mut reject_criterion: Option<usize> = None;
        for (i, criterion) in criteria.iter().enumerate() {
            match ifs_equality_key(criterion, self.locale) {
                Some(k) => {
                    if let Some(q) = query_key.as_mut() {
                        q.push(k);
                    }
                }
                None => {
                    query_key = None;
                    reject_criterion = Some(i);
                    break;
                }
            }
        }

        // Every criteria range must be the same shape as the sum range for the
        // parallel-offset mapping to be valid; otherwise fall through.
        let same_shape = ranges.iter().all(|r| {
            (r.right.row - r.left.row) == (sum_range.right.row - sum_range.left.row)
                && (r.right.column - r.left.column)
                    == (sum_range.right.column - sum_range.left.column)
        });

        if ifs_trace_enabled() && query_key.is_none() && n_rows >= IFS_INDEX_MIN_ROWS {
            let idx = reject_criterion.unwrap_or(usize::MAX);
            let kind = criteria
                .get(idx)
                .map(|c| match c {
                    CalcResult::Number(_) => "Number",
                    CalcResult::String(_) => "String",
                    CalcResult::Boolean(_) => "Boolean",
                    CalcResult::Range { .. } => "Range",
                    CalcResult::Array(_) => "Array",
                    CalcResult::Error { .. } => "Error",
                    CalcResult::EmptyCell => "EmptyCell",
                    CalcResult::EmptyArg => "EmptyArg",
                    CalcResult::Lambda(_) => "Lambda",
                })
                .unwrap_or("?");
            eprintln!(
                "[ifs] fast-path REJECT (non-equality criterion #{idx}, kind={kind}) \
                 sheet={} rows={} at cell r{}c{}",
                sum_range.left.sheet, n_rows, cell.row, cell.column
            );
        } else if ifs_trace_enabled() && !same_shape && n_rows >= IFS_INDEX_MIN_ROWS {
            eprintln!(
                "[ifs] fast-path REJECT (shape mismatch) sheet={} rows={} at cell r{}c{}",
                sum_range.left.sheet, n_rows, cell.row, cell.column
            );
        }

        if let Some(query_key) = query_key {
            if n_rows >= IFS_INDEX_MIN_ROWS && same_shape {
                let key = IfsCacheKey {
                    sum: (sum_range.left.sheet, left_row, left_column, right_row, right_column),
                    criteria: ranges
                        .iter()
                        .map(|r| (r.left.sheet, r.left.row, r.left.column, r.right.row, r.right.column))
                        .collect(),
                };
                if !self.ifs_cache.contains_key(&key) {
                    if ifs_trace_enabled() {
                        IFS_INDEX_BUILDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        eprintln!(
                            "[ifs] building index: sheet={} rows={} cols(criteria)={} at cell r{}c{}",
                            sum_range.left.sheet,
                            n_rows,
                            ranges.len(),
                            cell.row,
                            cell.column
                        );
                    }
                    let groups =
                        self.build_ifs_index(&sum_range, ranges.as_slice(), bounds, case_count);
                    self.ifs_cache.insert(key.clone(), groups);
                }
                if ifs_trace_enabled() {
                    IFS_FAST_HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
                let bucket = self
                    .ifs_cache
                    .get(&key)
                    .and_then(|g| g.groups.get(&query_key))
                    .cloned()
                    .unwrap_or_default();
                if let Some(err) = bucket.error {
                    let message = err.to_localized_error_string(self.language);
                    return Err(CalcResult::new_error(err, cell, message));
                }
                return Ok(bucket);
            }
        }

        // ---- Slow path: exact per-row scan. ----
        if ifs_trace_enabled() {
            IFS_SLOW_SCANS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        let mut fn_criteria = Vec::new();
        for criterion in criteria.iter() {
            fn_criteria.push(build_criteria(criterion, self.locale));
        }
        self.scan_ifs(&sum_range, ranges.as_slice(), &fn_criteria, bounds)
    }

    /// Resolves a *IFS range's effective bounds, clamping whole-row/column open
    /// references to the worksheet's used dimension (matching Excel, which does
    /// not scan the entire 1M-row grid).
    fn resolve_ifs_bounds(
        &mut self,
        sum_range: &Range,
        cell: CellReferenceIndex,
    ) -> Result<(i32, i32, i32, i32), CalcResult> {
        let left_row = sum_range.left.row;
        let left_column = sum_range.left.column;
        let mut right_row = sum_range.right.row;
        let mut right_column = sum_range.right.column;

        // Only touch the (relatively expensive) dimension when an open
        // whole-row/whole-column reference actually needs clamping.
        if (left_row == 1 && right_row == LAST_ROW)
            || (left_column == 1 && right_column == LAST_COLUMN)
        {
            let (max_row, max_column) = self.ifs_sheet_dimension(sum_range.left.sheet, cell)?;
            if left_row == 1 && right_row == LAST_ROW {
                right_row = max_row;
            }
            if left_column == 1 && right_column == LAST_COLUMN {
                right_column = max_column;
            }
        }
        Ok((left_row, left_column, right_row, right_column))
    }

    /// Returns `(max_row, max_column)` for a sheet, memoized for the duration of
    /// an evaluation pass. `Worksheet::dimension()` recomputes by scanning every
    /// populated cell; the *IFS bound resolver would otherwise call it once per
    /// SUMIFS/COUNTIFS/… over an open reference. The cache is cleared alongside
    /// `ifs_cache` whenever evaluation state resets, so a stale dimension can
    /// never outlive the pass that observed it.
    fn ifs_sheet_dimension(
        &mut self,
        sheet: u32,
        cell: CellReferenceIndex,
    ) -> Result<(i32, i32), CalcResult> {
        if let Some(dim) = self.ifs_dimension_cache.get(&sheet) {
            return Ok(*dim);
        }
        let dim = match self.workbook.worksheet(sheet) {
            Ok(s) => {
                let d = s.dimension();
                (d.max_row, d.max_column)
            }
            Err(_) => {
                return Err(CalcResult::new_error(
                    Error::ERROR,
                    cell,
                    format!("Invalid worksheet index: '{sheet}'"),
                ));
            }
        };
        self.ifs_dimension_cache.insert(sheet, dim);
        Ok(dim)
    }

    /// Builds the grouping index for one (sum range, criteria ranges) shape:
    /// every scanned row is bucketed by the tuple of its criteria-cell values.
    /// Rows whose criteria cell is empty/error (not indexable) are skipped —
    /// they can never satisfy an equality criterion with a non-empty target.
    fn build_ifs_index(
        &mut self,
        sum_range: &Range,
        ranges: &[Range],
        bounds: (i32, i32, i32, i32),
        case_count: usize,
    ) -> IfsGroups {
        let (left_row, left_column, right_row, right_column) = bounds;
        let mut groups: HashMap<Vec<IfsKeyPart>, IfsBucket> = HashMap::new();
        for row in left_row..=right_row {
            for column in left_column..=right_column {
                let mut key = Vec::with_capacity(case_count);
                let mut ok = true;
                for range in ranges.iter() {
                    let value = self.fetch_cell_value(CellReferenceIndex {
                        sheet: range.left.sheet,
                        row: range.left.row + row - sum_range.left.row,
                        column: range.left.column + column - sum_range.left.column,
                    });
                    match ifs_cell_key(&value) {
                        Some(k) => key.push(k),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                let v = self.fetch_cell_value(CellReferenceIndex {
                    sheet: sum_range.left.sheet,
                    row,
                    column,
                });
                let bucket = groups.entry(key).or_default();
                accumulate_ifs(bucket, &v);
            }
        }
        IfsGroups { groups }
    }

    /// Exact per-row scan producing the same aggregates as the index. Handles
    /// every criterion form (comparisons, wildcards, …) and propagates an error
    /// as soon as a matching row's aggregate cell is an error.
    fn scan_ifs(
        &mut self,
        sum_range: &Range,
        ranges: &[Range],
        fn_criteria: &[Criterion<'_>],
        bounds: (i32, i32, i32, i32),
    ) -> Result<IfsBucket, CalcResult> {
        let (left_row, left_column, right_row, right_column) = bounds;
        let mut bucket = IfsBucket::default();
        for row in left_row..=right_row {
            for column in left_column..=right_column {
                let mut is_true = true;
                for (range, fn_criterion) in ranges.iter().zip(fn_criteria.iter()) {
                    let value = self.fetch_cell_value(CellReferenceIndex {
                        sheet: range.left.sheet,
                        row: range.left.row + row - sum_range.left.row,
                        column: range.left.column + column - sum_range.left.column,
                    });
                    if !fn_criterion(&value) {
                        is_true = false;
                        break;
                    }
                }
                if is_true {
                    let v = self.fetch_cell_value(CellReferenceIndex {
                        sheet: sum_range.left.sheet,
                        row,
                        column,
                    });
                    if let CalcResult::Error { .. } = v {
                        return Err(v);
                    }
                    accumulate_ifs(&mut bucket, &v);
                }
            }
        }
        Ok(bucket)
    }

    /// Walks `sum_range` and applies `apply` to every numeric cell whose parallel
    /// cell in each criteria range satisfies the matching criterion. `ranges` and
    /// `fn_criteria` are parallel (one criteria range and one predicate per case).
    ///
    /// Used by the array-criteria (spilling) path of SUMIF.
    pub(crate) fn run_ifs<F>(
        &mut self,
        sum_range: &Range,
        ranges: &[Range],
        fn_criteria: &[Criterion<'_>],
        cell: CellReferenceIndex,
        mut apply: F,
    ) -> Result<(), CalcResult>
    where
        F: FnMut(f64),
    {
        let (left_row, left_column, right_row, right_column) =
            self.resolve_ifs_bounds(sum_range, cell)?;

        for row in left_row..right_row + 1 {
            for column in left_column..right_column + 1 {
                let mut is_true = true;
                for (range, fn_criterion) in ranges.iter().zip(fn_criteria.iter()) {
                    // We check if value in range n meets criterion n
                    let value = self.fetch_cell_value(CellReferenceIndex {
                        sheet: range.left.sheet,
                        row: range.left.row + row - sum_range.left.row,
                        column: range.left.column + column - sum_range.left.column,
                    });
                    if !fn_criterion(&value) {
                        is_true = false;
                        break;
                    }
                }
                if is_true {
                    let v = self.fetch_cell_value(CellReferenceIndex {
                        sheet: sum_range.left.sheet,
                        row,
                        column,
                    });
                    match v {
                        CalcResult::Number(n) => apply(n),
                        CalcResult::Error { .. } => return Err(v),
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// Evaluates `node` and requires it to be a single-sheet range.
    fn node_to_range(
        &mut self,
        node: &Node,
        cell: CellReferenceIndex,
    ) -> Result<Range, CalcResult> {
        let value = self.evaluate_node_in_context(node, cell);
        if value.is_error() {
            return Err(value);
        }
        if let CalcResult::Range { left, right } = value {
            if left.sheet != right.sheet {
                return Err(CalcResult::new_error(
                    Error::VALUE,
                    cell,
                    "Ranges are in different sheets".to_string(),
                ));
            }
            Ok(Range { left, right })
        } else {
            Err(CalcResult::new_error(
                Error::VALUE,
                cell,
                "Expected a range".to_string(),
            ))
        }
    }

    /// SUMIF where the `criteria` argument may be a single value, a range or an
    /// array. A scalar criterion yields a single sum; a range or array criterion
    /// spills one sum per criterion element, preserving the criteria's shape.
    pub(crate) fn sumif(
        &mut self,
        criteria_range: &Node,
        criteria: &Node,
        sum_range: &Node,
        cell: CellReferenceIndex,
    ) -> CalcResult {
        // Collect the criteria into a 2-D grid of scalar values. A scalar
        // criterion takes the ordinary (non-spilling) SUMIFS path.
        let criteria_grid: Vec<Vec<CalcResult>> = match self
            .evaluate_node_in_context(criteria, cell)
        {
            CalcResult::Range { left, right } => {
                if left.sheet != right.sheet {
                    return CalcResult::new_error(
                        Error::VALUE,
                        cell,
                        "Ranges are in different sheets".to_string(),
                    );
                }
                let mut grid = Vec::new();
                for r in left.row..=right.row {
                    let mut row = Vec::new();
                    for c in left.column..=right.column {
                        row.push(self.evaluate_cell(CellReferenceIndex {
                            sheet: left.sheet,
                            row: r,
                            column: c,
                        }));
                    }
                    grid.push(row);
                }
                grid
            }
            CalcResult::Array(array) => array
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|node| array_node_to_calc_result(node, cell))
                        .collect()
                })
                .collect(),
            _ => {
                // Single criterion: delegate to SUMIFS, which returns a scalar.
                let arguments = vec![sum_range.clone(), criteria_range.clone(), criteria.clone()];
                return self.fn_sumifs(&arguments, cell);
            }
        };

        // Range/array criteria: resolve the ranges once, then compute one sum
        // per criterion and spill the results.
        let sum_range = match self.node_to_range(sum_range, cell) {
            Ok(r) => r,
            Err(e) => return e,
        };
        let criteria_range = match self.node_to_range(criteria_range, cell) {
            Ok(r) => r,
            Err(e) => return e,
        };

        let mut output: Vec<Vec<ArrayNode>> = Vec::with_capacity(criteria_grid.len());
        for criteria_row in &criteria_grid {
            let mut out_row: Vec<ArrayNode> = Vec::with_capacity(criteria_row.len());
            for criterion in criteria_row {
                let fn_criteria = [build_criteria(criterion, self.locale)];
                let mut total = 0.0;
                let node = match self.run_ifs(
                    &sum_range,
                    std::slice::from_ref(&criteria_range),
                    &fn_criteria,
                    cell,
                    |v| total += v,
                ) {
                    Ok(()) => ArrayNode::Number(total),
                    Err(CalcResult::Error { error, .. }) => ArrayNode::Error(error),
                    Err(_) => ArrayNode::Error(Error::ERROR),
                };
                out_row.push(node);
            }
            output.push(out_row);
        }
        CalcResult::Array(output)
    }

    pub(crate) fn fn_averageifs(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        let bucket = match self.ifs_aggregate(args, cell) {
            Ok(b) => b,
            Err(e) => return e,
        };
        if bucket.count == 0.0 {
            return CalcResult::Error {
                error: Error::DIV,
                origin: cell,
                message: "division by 0".to_string(),
            };
        }
        CalcResult::Number(bucket.sum / bucket.count)
    }

    pub(crate) fn fn_minifs(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        let bucket = match self.ifs_aggregate(args, cell) {
            Ok(b) => b,
            Err(e) => return e,
        };
        // No matching numeric cell -> 0, matching the original behavior.
        CalcResult::Number(if bucket.count == 0.0 { 0.0 } else { bucket.min })
    }

    pub(crate) fn fn_maxifs(&mut self, args: &[Node], cell: CellReferenceIndex) -> CalcResult {
        let bucket = match self.ifs_aggregate(args, cell) {
            Ok(b) => b,
            Err(e) => return e,
        };
        CalcResult::Number(if bucket.count == 0.0 { 0.0 } else { bucket.max })
    }
}
