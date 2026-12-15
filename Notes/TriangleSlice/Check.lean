import Notes.TriangleSlice.Proof
import P.Auxiliary.S.SubmodularityOfGroupHeights
import Lean

open Finset TriangleSlice AuxiliaryTheory AuxiliaryTheory.ImportedChain

example : (type_of% @TriangleSlice.square) = (type_of% @diagonal_restricts_triangle_slice) := rfl
example : (type_of% @squareBound) = (type_of% @three_label_log_bound) := rfl
example : (type_of% @halfPerimeter) =
    (type_of% @TensorValuation.two_g_triangle_le_perimeter) := rfl

-- All three edge tests pass, but the diagonal sums to 1 instead of 2.
private def mixed : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 1], ![0, 0, 2], ![1, 0, 1]]

example : degree_blockSum_ge 2 mixed = 1 := by
  rw [triangle_tensor_apply, ite_eq_left (by decide)]

example : ∑ v, triangleWeight 2 v (mixed v) = 9 := by
  rw [Fin.sum_univ_three]
  decide

example : TriangleSlice.slice 2 mixed = 0 := by
  rw [TriangleSlice.slice, Fin.sum_univ_three, ite_eq_right (by decide)]

example : Fintype.card (Codes 2) = 6 := by rw [card_codes]

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``rowsEqual, ``restrictSlice, ``TriangleSlice.square, ``logBound,
      ``squareBound, ``encode_injective, ``encode_sum, ``card_codes, ``fullBound,
      ``halfPerimeter, ``diagonal_restricts_triangle_slice, ``three_label_log_bound,
      ``TensorValuation.two_g_triangle_le_perimeter] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``restrictSlice, [``rowsEqual, ``triangle_weight_min_iff]),
      (``logBound, [``val_min_weight_slice_le, ``sum_triangle_weight_eq]),
      (``TriangleSlice.square, [``restrictSlice]),
      (``squareBound, [``logBound, ``TriangleSlice.square]),
      (``fullBound, [``logBound, ``restrictSlice, ``encode_injective, ``encode_sum, ``card_codes]),
      (``halfPerimeter, [``squareBound, ``le_of_nat_mul_le_add_const2])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
