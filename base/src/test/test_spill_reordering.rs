#![allow(clippy::unwrap_used)]
//! Verifies phase-1 spill ordering: a dynamic-array spill that reads the output
//! of another spill defined *later* in natural (row/col) order must still be
//! evaluated in dependency order. Exercises the reorder path of `evaluate()`.

use crate::test::util::new_empty_model;

#[test]
fn spill_reads_later_spill_area() {
    let mut model = new_empty_model();
    // Source data A1:A3.
    model._set("A1", "1");
    model._set("A2", "2");
    model._set("A3", "3");

    // C1 (earlier in order) reads the spill produced by E1 (later). E1 spills a
    // transposed copy of A1:A3 into E1:G1; C1 sums E1:E3. Natural order would
    // evaluate C1 before E1 has spilled, so phase 1 must reorder.
    model._set("C1", "=SUM(E1:E3)");
    model._set("E1", "=TRANSPOSE(A1:A3)");

    model.evaluate();
    // TRANSPOSE of a 3x1 column is a 1x3 row: E1,F1,G1 = 1,2,3.
    assert_eq!(model._get_text("E1"), "1");
    assert_eq!(model._get_text("F1"), "2");
    assert_eq!(model._get_text("G1"), "3");
    // C1 sums E1:E3 = just E1 (=1) since F/G are in different columns.
    assert_eq!(model._get_text("C1"), "1");
}

#[test]
fn spill_chain_reverse_order() {
    // T spills from a source, M spills reading T's spill, A reads M's spill —
    // arranged so natural order is the reverse of dependency order, forcing
    // multiple reorders in phase 1.
    let mut model = new_empty_model();
    model._set("Z1", "5");
    model._set("Z2", "6");
    model._set("Z3", "7");
    model._set("A1", "=SUM(M1:M3)");
    model._set("M1", "=T1:T3+0"); // reads T's spill, itself spills M1:M3
    model._set("T1", "=Z1:Z3+0"); // spills T1:T3 = 5,6,7
    model.evaluate();
    assert_eq!(model._get_text("T1"), "5");
    assert_eq!(model._get_text("T3"), "7");
    assert_eq!(model._get_text("M1"), "5");
    assert_eq!(model._get_text("M3"), "7");
    assert_eq!(model._get_text("A1"), "18"); // 5+6+7
}
