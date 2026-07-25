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

// The spill order is cached across evaluations and reused when the spill
// structure is unchanged. This exercises that reuse path: the same model is
// evaluated repeatedly, and an *input value* is changed between evaluations
// (which leaves the spill structure — and thus the cached order — valid). The
// reordered chain from `spill_chain_reverse_order` must stay correct every
// time, proving the cached order is still a valid dependency order.
#[test]
fn spill_order_cache_survives_value_change() {
    let mut model = new_empty_model();
    model._set("Z1", "5");
    model._set("Z2", "6");
    model._set("Z3", "7");
    model._set("A1", "=SUM(M1:M3)");
    model._set("M1", "=T1:T3+0"); // reads T's spill, itself spills
    model._set("T1", "=Z1:Z3+0"); // spills T1:T3

    // First evaluation: builds the spill-order cache.
    model.evaluate();
    assert_eq!(model._get_text("A1"), "18"); // 5+6+7

    // Second evaluation with no changes: must hit the cache and stay correct.
    model.evaluate();
    assert_eq!(model._get_text("T1"), "5");
    assert_eq!(model._get_text("M3"), "7");
    assert_eq!(model._get_text("A1"), "18");

    // Change an input *value* (not structure). The cached order is still valid;
    // the recomputed spills must reflect the new inputs.
    model.set_user_input(0, 1, 26, "10".to_string()).unwrap(); // Z1 = 10
    model.evaluate();
    assert_eq!(model._get_text("T1"), "10"); // T1:T3 now 10,6,7
    assert_eq!(model._get_text("M1"), "10");
    assert_eq!(model._get_text("A1"), "23"); // 10+6+7
}

// Changing a spill's *formula* changes the structure fingerprint, so the cached
// order must be rebuilt rather than blindly reused. Here the second evaluation
// swaps which cell depends on which, inverting the required order.
#[test]
fn spill_order_cache_rebuilds_on_formula_change() {
    let mut model = new_empty_model();
    model._set("A1", "1");
    model._set("A2", "2");
    model._set("A3", "3");
    model._set("B1", "10");
    model._set("B2", "20");
    model._set("B3", "30");

    // Initially: C1 reads E's spill; E spills from A.
    model._set("C1", "=SUM(E1:E3)");
    model._set("E1", "=TRANSPOSE(A1:A3)"); // -> E1:G1 = 1,2,3
    model.evaluate();
    assert_eq!(model._get_text("C1"), "1"); // sum of E1:E3 = E1 only = 1

    // Change E1's formula to spill from B instead. Structure fingerprint changes
    // (E1's formula index differs), so the order is rebuilt; result must update.
    model
        .set_user_input(0, 1, 5, "=TRANSPOSE(B1:B3)".to_string())
        .unwrap(); // E1
    model.evaluate();
    assert_eq!(model._get_text("E1"), "10");
    assert_eq!(model._get_text("C1"), "10"); // now E1 = 10
}

// The verify fast path may skip the ordering-violation scan on a warm cache hit
// only when the spill area/dependency rectangles are unchanged. A spill whose
// *size* depends on a cell value (SEQUENCE(n)) keeps the same formula — hence
// the same structure fingerprint and an order-cache hit — yet can grow across a
// recalc. If growth is not detected, a stale order could leave a dependent spill
// reading a region that is only written later. This test grows such a spill and
// asserts the result stays correct, proving the rectangle change is detected and
// the scan re-runs.
#[test]
fn verify_cache_falls_back_when_spill_grows() {
    let mut model = new_empty_model();
    // A1 controls the height of a SEQUENCE spill anchored at A3 (spills down
    // column A from A3). B1 sums a slice of column A that the spill grows into.
    model._set("A1", "2"); // initial SEQUENCE height
    model._set("A3", "=SEQUENCE(A1)"); // spills A3:A(2+height-1)
    // C1 reads a fixed window A3:A8 of the spill; its value must reflect however
    // many SEQUENCE rows currently fall in that window.
    model._set("C1", "=SUM(A3:A8)");

    // Height 2 -> A3=1, A4=2 ; sum = 3.
    model.evaluate();
    assert_eq!(model._get_text("A3"), "1");
    assert_eq!(model._get_text("A4"), "2");
    assert_eq!(model._get_text("C1"), "3");

    // Re-evaluate unchanged: warm hit, verify fast path may skip the scan.
    model.evaluate();
    assert_eq!(model._get_text("C1"), "3");

    // Grow the spill via a *value* change (same formula => same fingerprint =>
    // order-cache hit). SEQUENCE(5) now spills A3:A7 = 1..5; sum of A3:A8 = 15.
    // The spill area rectangle changed, so verification must re-run and the
    // result must update.
    model.set_user_input(0, 1, 1, "5".to_string()).unwrap(); // A1 = 5
    model.evaluate();
    assert_eq!(model._get_text("A3"), "1");
    assert_eq!(model._get_text("A7"), "5");
    assert_eq!(model._get_text("C1"), "15");

    // Shrink it back down; must track the change again.
    model.set_user_input(0, 1, 1, "2".to_string()).unwrap(); // A1 = 2
    model.evaluate();
    assert_eq!(model._get_text("C1"), "3");
}
