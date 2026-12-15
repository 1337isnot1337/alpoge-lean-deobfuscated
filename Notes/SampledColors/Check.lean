import Notes.SampledColors.Proof
import P.Auxiliary.T.TensorDegenerationAndColorConstraints
import Lean

open Finset AuxiliaryTheory AuxiliaryTheory.TensorDegeneration SampledColors

example : (type_of% @copiedColor) = (type_of% @diagonalColorTensor) := rfl
example : @copiedColor = @diagonalColorTensor := rfl

-- Specialize the two general statements to the original sample count.
theorem archivedIndicator : type_of% @coeff_sum_prod_weights_eq_indicator := by
  intro V X instF instD M S q s₀ hq hs c x hc D hD i hi
  apply SampledColors.indicator hq hs c x hc hD _ hi
  rw [mul_assoc]
  omega

theorem archivedCopy : type_of% @exists_diagonalColor_degeneration := by
  intro V X instF instD instFX instDX M instM S hS q hq c
  apply copyWith M S hS q hq c (2 * S.card * M + 1)
  rw [mul_assoc]
  omega

-- Two vertices, two colors. For the top color, three nodes give zero
-- at every node, whereas four recover the requested cubic moment.
example (ρ : Fin 3) : (lagrangeBasis ρ).coeff (1 + 2) = 0 :=
  missingMoment (by decide) ρ

example : ∑ ρ : Fin 4, (lagrangeBasis ρ).coeff 3 * branchSpace ρ ^ 3 = 1 := by
  simpa using sum_basis_coeff_mul_node_pow (show 3 < 4 by decide) 3

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``visibleMoments, ``visibleBelow, ``filterAt, ``missingMoment,
      ``SampledColors.indicator, ``copyWith, ``archivedIndicator, ``archivedCopy,
      ``coeff_sum_prod_weights_eq_indicator, ``exists_diagonalColor_degeneration] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``archivedCopy, [``copyWith]), (``archivedIndicator, [``SampledColors.indicator]),
      (``copyWith, [``SampledColors.indicator, ``sum_extendedWeight_tensor_diagonal]),
      (``SampledColors.indicator, [``filterAt, ``coeff_prod_selector_eq_indicator]),
      (``filterAt, [``visibleMoments, ``visibleBelow, ``conductorExponent_eq])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
