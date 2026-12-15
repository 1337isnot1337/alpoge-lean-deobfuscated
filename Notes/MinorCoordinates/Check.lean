import Notes.MinorCoordinates.Proof
import P.Vojta.L.LogJacobianMinorRatioIntegrality
import Lean

open ArithmeticCore.V.LogJacobianBounds

namespace MinorCoordinates

theorem sourceRecovery : type_of% @sum_det_updateRow_div_det_mul := by
  intro K _ _ s M hM r j
  exact recover M hM r j

theorem sourceMembership : type_of% @det_mem_valuation_subring := by
  intro K _ _ n _ _ O X h
  exact det_mem O.toSubring X h

/-- Select rows of the actual logarithmic derivative matrix. -/
theorem log_test {K ι n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    (O : ValuationSubring K) (D : n → Derivation ℚ K K) (u : ι → K)
    (B : n → ι) (hB : logJacobian2 D (u ∘ B) ≠ 0) :
    (∀ C : n → ι, logJacobian2 D (u ∘ C) / logJacobian2 D (u ∘ B) ∈ O) ↔
      ∀ k i, logJacobian2 D (u ∘ Function.update B k i) / logJacobian2 D (u ∘ B) ∈ O :=
  test_one_row O.toSubring (logDerivativeMatrix D u) B hB

/-- The two new rows have coordinates (1,2) and (1,−1) in the old basis. -/
theorem example_ratios :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 0; 0, 1/3]
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 2/3; 1/2, -1/3]
    M.det = 1/6 ∧
    (M.updateRow 0 (A 0)).det / M.det = 1 ∧ (M.updateRow 1 (A 0)).det / M.det = 2 ∧
    (M.updateRow 0 (A 1)).det / M.det = 1 ∧ (M.updateRow 1 (A 1)).det / M.det = -1 ∧
    A.det / M.det = -3 := by
  norm_num [Matrix.det_fin_two]

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := [``sum_det_updateRow_div_det_mul, ``det_mem_valuation_subring]
  for name in source ++ [``cleared, ``recover, ``det_mem, ``test_one_row, ``sourceRecovery,
      ``sourceMembership, ``log_test, ``example_ratios] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [(``sourceRecovery, [``recover]), (``sourceMembership, [``det_mem]),
      (``log_test, [``test_one_row]), (``test_one_row, [``recover, ``det_mem]),
      (``recover, [``cleared]), (``cleared, [``Matrix.mulVec_cramer])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing {step} in {name}"
    for orig in source do
      if deps.contains orig then throwError "{name} uses {orig}"

end MinorCoordinates
