#![allow(clippy::unwrap_used)]

use crate::model::Model;
use crate::test::util::new_empty_model;

#[test]
fn test_fn_sumifs_arguments() {
    let mut model = new_empty_model();

    // Incorrect number of arguments
    model._set("A1", "=SUMIFS()");
    model._set("A2", "=SUMIFS(B2:B9)");
    model._set("A3", "=SUMIFS(B2:B9,C2:C9)");
    model._set("A4", "=SUMIFS(B2:B9,C2:C9,\"=A*\",D2:D9)");

    // Correct (Sum everything in column 'B' if column 'C' starts with "A")
    model._set("A5", "=SUMIFS(B2:B9,C2:C9,\"=A*\")");

    // Data
    model._set("B2", "5");
    model._set("B3", "4");
    model._set("B4", "15");
    model._set("B5", "22");
    model._set("B6", "=NA()");
    model._set("C2", "Apples");
    model._set("C3", "Bananas");
    model._set("C4", "Almonds");
    model._set("C5", "Yoni");
    model._set("C6", "Mandarin");

    model.evaluate();

    // Error (Incorrect number of arguments)
    assert_eq!(model._get_text("A1"), *"#ERROR!");
    assert_eq!(model._get_text("A2"), *"#ERROR!");
    assert_eq!(model._get_text("A3"), *"#ERROR!");
    assert_eq!(model._get_text("A4"), *"#ERROR!");

    // Correct
    assert_eq!(model._get_text("A5"), *"20");
}

// Date-string criteria reach build_criteria via two distinct paths:
//   * fn_countifs has its own criteria loop (covered by test_fn_count.rs)
//   * apply_ifs is the shared path behind SUMIF, SUMIFS, AVERAGEIF,
//     AVERAGEIFS, MAXIFS, MINIFS — exercised here.
//
// Layout:
//   B2..B8  = 45131..45137 (2023-07-24 .. 2023-07-30, all "<7/31/2023")
//   B9      = 45138        (2023-07-31, the criterion target)
//   B10..B11= 45139, 45200 (after 7/31/2023)
//   C2..C8  = 1..7         (matches "<7/31/2023")
//   C9      = 100          (matches "7/31/2023")
//   C10..C11= 99, 50       (matches ">7/31/2023")
fn populate_date_apply_ifs_data(model: &mut Model) {
    let date_serials = [45131, 45132, 45133, 45134, 45135, 45136, 45137];
    let values = [1, 2, 3, 4, 5, 6, 7];
    for (idx, (serial, value)) in date_serials.iter().zip(values.iter()).enumerate() {
        let row = idx + 2;
        model._set(&format!("B{row}"), &serial.to_string());
        model._set(&format!("C{row}"), &value.to_string());
    }
    model._set("B9", "45138");
    model._set("C9", "100");
    model._set("B10", "45139");
    model._set("C10", "99");
    model._set("B11", "45200");
    model._set("C11", "50");
}

#[test]
fn test_apply_ifs_date_criterion_covers_all_consumers() {
    // One worksheet, one criterion shape, every apply_ifs consumer probed.
    // If a future change drops the locale at the apply_ifs call site, every
    // assertion below collapses to 0 / DIV-by-0 and the test fails loudly.
    let mut model = new_empty_model();
    populate_date_apply_ifs_data(&mut model);

    // SUMIF / SUMIFS — sum of C where B "<7/31/2023" is 1+2+3+4+5+6+7 = 28
    model._set("A1", "=SUMIF(B2:B11, \"<7/31/2023\", C2:C11)");
    model._set("A2", "=SUMIFS(C2:C11, B2:B11, \"<7/31/2023\")");
    // AVERAGEIF / AVERAGEIFS — 28 / 7 = 4
    model._set("A3", "=AVERAGEIF(B2:B11, \"<7/31/2023\", C2:C11)");
    model._set("A4", "=AVERAGEIFS(C2:C11, B2:B11, \"<7/31/2023\")");
    // MAXIFS / MINIFS over the same range
    model._set("A5", "=MAXIFS(C2:C11, B2:B11, \"<7/31/2023\")");
    model._set("A6", "=MINIFS(C2:C11, B2:B11, \"<7/31/2023\")");

    // Use a different operator (>=) on SUMIFS / MAXIFS / MINIFS to exercise
    // a second branch of build_criteria through the apply_ifs path.
    // C cells where B >= 7/31/2023 are C9=100, C10=99, C11=50 -> sum 249
    model._set("A7", "=SUMIFS(C2:C11, B2:B11, \">=7/31/2023\")");
    model._set("A8", "=MAXIFS(C2:C11, B2:B11, \">=7/31/2023\")");
    model._set("A9", "=MINIFS(C2:C11, B2:B11, \">=7/31/2023\")");

    model.evaluate();

    assert_eq!(model._get_text("A1"), *"28");
    assert_eq!(model._get_text("A2"), *"28");
    assert_eq!(model._get_text("A3"), *"4");
    assert_eq!(model._get_text("A4"), *"4");
    assert_eq!(model._get_text("A5"), *"7");
    assert_eq!(model._get_text("A6"), *"1");
    assert_eq!(model._get_text("A7"), *"249");
    assert_eq!(model._get_text("A8"), *"100");
    assert_eq!(model._get_text("A9"), *"50");
}

#[test]
fn test_apply_ifs_date_criterion_respects_locale() {
    // Build the same workbook under en-GB (D/M/Y). "31/7/2023" is only a
    // valid date under a D/M/Y locale; if apply_ifs ever stops forwarding
    // self.locale to build_criteria, en's M/D/Y rules would reject this
    // string and SUMIFS would collapse to 0.
    let mut model = Model::new_empty("model", "en-GB", "UTC", "en").unwrap();
    populate_date_apply_ifs_data(&mut model);

    model._set("A1", "=SUMIFS(C2:C11, B2:B11, \"<31/7/2023\")");
    model._set("A2", "=AVERAGEIFS(C2:C11, B2:B11, \"<31/7/2023\")");
    model._set("A3", "=MAXIFS(C2:C11, B2:B11, \"<31/7/2023\")");
    model._set("A4", "=MINIFS(C2:C11, B2:B11, \"<31/7/2023\")");

    model.evaluate();

    assert_eq!(model._get_text("A1"), *"28");
    assert_eq!(model._get_text("A2"), *"4");
    assert_eq!(model._get_text("A3"), *"7");
    assert_eq!(model._get_text("A4"), *"1");
}

// An empty criterion target (a blank referenced cell) must match exactly the
// numeric-zero cells of the criteria range — the semantics of
// `result_is_equal_to_empty`. This is the actuarial pattern that dominates the
// Universal model: SUMIFS whose lookup key is a blank header cell. The fix
// makes the fast index path recognize the empty criterion; this test pins the
// result so the fast/slow paths cannot diverge.
#[test]
fn test_fn_sumifs_empty_criterion_small_slow_path() {
    let mut model = new_empty_model();
    // Criterion cell E1 is left blank -> empty criterion.
    // Sum B where C == (empty). Empty matches numeric 0 only.
    model._set("B1", "10");
    model._set("C1", "0"); // matches empty
    model._set("B2", "20");
    model._set("C2", "5"); // no match
    model._set("B3", "30");
    model._set("C3", "0"); // matches empty
    model._set("B4", "40");
    model._set("C4", ""); // blank criteria cell: NOT numeric 0 -> no match
    model._set("A1", "=SUMIFS(B1:B4,C1:C4,E1)");

    model.evaluate();

    // 10 + 30 = 40 (only the numeric-zero rows)
    assert_eq!(model._get_text("A1"), *"40");
}

// Same semantics but over a >= IFS_INDEX_MIN_ROWS (64) range so the evaluation
// takes the memoized fast-index path. The answer must equal the slow path's.
#[test]
fn test_fn_sumifs_empty_criterion_large_fast_path() {
    let mut model = new_empty_model();
    // 100 rows. Row i: B = i, C = i % 3 (so C==0 on rows 3,6,9,...).
    let mut expected = 0i64;
    for i in 1..=100 {
        model._set(&format!("B{i}"), &i.to_string());
        let c = i % 3;
        model._set(&format!("C{i}"), &c.to_string());
        if c == 0 {
            expected += i as i64;
        }
    }
    // F1 left blank -> empty criterion; matches C==0 rows.
    model._set("A1", "=SUMIFS(B1:B100,C1:C100,F1)");

    model.evaluate();

    assert_eq!(model._get_text("A1"), expected.to_string());
}

// Whole-column open references (B:B, C:C) must be clamped to the used range,
// not scanned to row 1,048,576, and must give the same answer whether the
// dimension is computed fresh or served from the memoized ifs_dimension_cache.
// Two SUMIFS over the same sheet exercise the cache miss then hit.
#[test]
fn test_fn_sumifs_whole_column_reference_clamped() {
    let mut model = new_empty_model();
    let mut expected_a = 0i64;
    let mut expected_b = 0i64;
    for i in 1..=200 {
        model._set(&format!("B{i}"), &i.to_string());
        let c = i % 4;
        model._set(&format!("C{i}"), &c.to_string());
        if c == 1 {
            expected_a += i as i64;
        }
        if c == 2 {
            expected_b += i as i64;
        }
    }
    // Two calls, same sheet: first populates ifs_dimension_cache, second hits it.
    model._set("A1", "=SUMIFS(B:B,C:C,1)");
    model._set("A2", "=SUMIFS(B:B,C:C,2)");

    model.evaluate();

    assert_eq!(model._get_text("A1"), expected_a.to_string());
    assert_eq!(model._get_text("A2"), expected_b.to_string());
}
