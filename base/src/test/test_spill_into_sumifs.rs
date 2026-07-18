#![allow(clippy::unwrap_used)]
//! Reproduces the Universal-Model liability pattern: a dynamic-array spill
//! header (UNIQUE / SORT / TRANSPOSE over a data column) feeds a SUMIFS whose
//! criterion references a single cell of that spilled header.

use crate::test::util::new_empty_model;

// Build a tiny AFM-like table in columns L (date), N (value), O (mapping).
fn seed_data(model: &mut crate::model::Model) {
    // L: dates (as serials), N: values, O: mapping
    let rows = [
        (1, 46192.0, 100.0, "Prem"),
        (2, 46192.0, 5.0, "Fee"),
        (3, 46222.0, 200.0, "Prem"),
        (4, 46222.0, 7.0, "Fee"),
        (5, 46192.0, 50.0, "Prem"),
    ];
    for (r, d, v, m) in rows {
        model._set(&format!("L{r}"), &d.to_string());
        model._set(&format!("N{r}"), &v.to_string());
        model._set(&format!("O{r}"), m);
    }
}

#[test]
fn transpose_spill_header_feeds_sumifs() {
    let mut model = new_empty_model();
    seed_data(&mut model);
    // A1 spills a transposed unique date list horizontally: put dates in D1:D2, transpose.
    model._set("A10", "46192");
    model._set("A11", "46222");
    model._set("D1", "=TRANSPOSE(A10:A11)"); // spills to D1:E1
    // SUMIFS Prem for date in D1 (46192): 100 + 50 = 150
    model._set("D2", r#"=SUMIFS(N:N, L:L, D$1, O:O, "Prem")"#);
    model.evaluate();
    println!("TRANSPOSE: D1={} E1={}", model._get_text("D1"), model._get_text("E1"));
    println!("TRANSPOSE SUMIFS: D2={}", model._get_text("D2"));
    assert_eq!(model._get_text("D1"), "46192");
    assert_eq!(model._get_text("E1"), "46222");
    assert_eq!(model._get_text("D2"), "150");
}

#[test]
fn unique_spill_header_feeds_sumifs() {
    let mut model = new_empty_model();
    seed_data(&mut model);
    // Row 20: UNIQUE of the date column, then feed SUMIFS.
    model._set("D20", "=_xlfn.UNIQUE(L1:L5)"); // spills vertically D20:D21 (46192,46222)
    model._set("F20", r#"=SUMIFS(N:N, L:L, D20, O:O, "Prem")"#);
    model.evaluate();
    println!("UNIQUE: D20={} D21={} D22={}", model._get_text("D20"), model._get_text("D21"), model._get_text("D22"));
    println!("UNIQUE SUMIFS: F20={}", model._get_text("F20"));
    // UNIQUE(46192,46192,46222,46222,46192) -> 46192, 46222
    assert_eq!(model._get_text("D20"), "46192");
    assert_eq!(model._get_text("D21"), "46222");
    assert_eq!(model._get_text("F20"), "150");
}

#[test]
fn sort_unique_transpose_header_feeds_sumifs() {
    // The exact Universal-Model row-48 shape: TRANSPOSE(SORT(UNIQUE(col)))
    let mut model = new_empty_model();
    seed_data(&mut model);
    model._set("D30", "=TRANSPOSE(_xlfn._xlws.SORT(_xlfn.UNIQUE(L1:L5),,1))"); // horizontal sorted unique
    model._set("D31", r#"=SUMIFS(N:N, L:L, D$30, O:O, "Prem")"#);
    model._set("E31", r#"=SUMIFS(N:N, L:L, E$30, O:O, "Prem")"#);
    model.evaluate();
    println!(
        "SORT/UNIQUE/TRANSPOSE: D30={} E30={} F30={}",
        model._get_text("D30"), model._get_text("E30"), model._get_text("F30")
    );
    println!("chain SUMIFS: D31={} E31={}", model._get_text("D31"), model._get_text("E31"));
    assert_eq!(model._get_text("D30"), "46192");
    assert_eq!(model._get_text("E30"), "46222");
    assert_eq!(model._get_text("D31"), "150"); // Prem @46192
    assert_eq!(model._get_text("E31"), "200"); // Prem @46222
}

#[test]
fn sequence_spill_basic() {
    let mut model = new_empty_model();
    model._set("A1", "=_xlfn.SEQUENCE(3)");
    model.evaluate();
    println!("SEQUENCE: A1={} A2={} A3={}", model._get_text("A1"), model._get_text("A2"), model._get_text("A3"));
    assert_eq!(model._get_text("A1"), "1");
    assert_eq!(model._get_text("A2"), "2");
    assert_eq!(model._get_text("A3"), "3");
}

#[test]
fn narrow_nested_array_layers() {
    let mut model = new_empty_model();
    seed_data(&mut model);
    // Layer 1: UNIQUE alone (range input) -- already known good, re-check
    model._set("A1", "=_xlfn.UNIQUE(L1:L5)");
    // Layer 2: SORT of a range
    model._set("B1", "=_xlfn._xlws.SORT(L1:L5)");
    // Layer 3: SORT of UNIQUE (array input to SORT)
    model._set("C1", "=_xlfn._xlws.SORT(_xlfn.UNIQUE(L1:L5))");
    // Layer 4: TRANSPOSE of a range
    model._set("A20", "=TRANSPOSE(L1:L5)");
    // Layer 5: TRANSPOSE of UNIQUE (array input to TRANSPOSE)
    model._set("A22", "=TRANSPOSE(_xlfn.UNIQUE(L1:L5))");
    // Layer 6: SORT with explicit args of UNIQUE
    model._set("E1", "=_xlfn._xlws.SORT(_xlfn.UNIQUE(L1:L5),,1)");
    model.evaluate();
    println!("L1 UNIQUE:            A1={}", model._get_text("A1"));
    println!("L2 SORT(range):       B1={}", model._get_text("B1"));
    println!("L3 SORT(UNIQUE):      C1={}", model._get_text("C1"));
    println!("L4 TRANSPOSE(range):  A20={}", model._get_text("A20"));
    println!("L5 TRANSPOSE(UNIQUE): A22={}", model._get_text("A22"));
    println!("L6 SORT(UNIQUE,,1):   E1={}", model._get_text("E1"));
}

#[test]
fn sort_empty_middle_arg() {
    let mut model = new_empty_model();
    model._set("A1", "3"); model._set("A2", "1"); model._set("A3", "2");
    model._set("C1", "=_xlfn._xlws.SORT(A1:A3)");        // no args
    model._set("D1", "=_xlfn._xlws.SORT(A1:A3,1,1)");    // explicit index+order
    model._set("E1", "=_xlfn._xlws.SORT(A1:A3,,1)");     // omitted index
    model._set("F1", "=_xlfn._xlws.SORT(A1:A3,,-1)");    // omitted index, desc
    model.evaluate();
    println!("SORT():       C1={}", model._get_text("C1"));
    println!("SORT(,1,1):   D1={}", model._get_text("D1"));
    println!("SORT(,,1):    E1={}", model._get_text("E1"));
    println!("SORT(,,-1):   F1={}", model._get_text("F1"));
}

#[test]
fn index_with_array_row_arg_spills() {
    let mut model = new_empty_model();
    // A lookup column (like SOFR_DISC): A1..A5
    model._set("A1", "10"); model._set("A2", "20"); model._set("A3", "30");
    model._set("A4", "40"); model._set("A5", "50");
    // A spilled row of indices in C1:E1 (like Month+1): 2,3,4
    model._set("H1", "2"); model._set("H2", "3"); model._set("H3", "4");
    model._set("C1", "=TRANSPOSE(H1:H3)");     // spills 2,3,4 across C1:E1
    // INDEX(A1:A5, {2,3,4}, 1) should spill -> 20,30,40
    model._set("C3", "=INDEX(A1:A5, C1:E1, 1)");
    model.evaluate();
    println!("row idx C1={} D1={} E1={}", model._get_text("C1"), model._get_text("D1"), model._get_text("E1"));
    println!("INDEX spill C3={} D3={} E3={}", model._get_text("C3"), model._get_text("D3"), model._get_text("E3"));
    assert_eq!(model._get_text("C3"), "20");
    assert_eq!(model._get_text("D3"), "30");
    assert_eq!(model._get_text("E3"), "40");
}

#[test]
fn text_with_literal_suffix() {
    let mut model = new_empty_model();
    model._set("A1", "2.2551782");
    model._set("B1", r#"=TEXT(A1,"0.0x")"#); // literal 'x' after the number
    model._set("B2", r#"=TEXT(A1,"0.0")"#); // plain, known-good
    model.evaluate();
    println!("B1 (0.0x) = {}", model._get_text("B1"));
    println!("B2 (0.0)  = {}", model._get_text("B2"));
    assert_eq!(model._get_text("B2"), "2.3");
    assert_eq!(model._get_text("B1"), "2.3x");
}
