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

-- Both vertices in S have color 1. The third vertex records 1, and
-- the auxiliary indices on S agree. The target entry is therefore 1.
namespace TwoColors

private def S : Finset (Fin 3) := {0, 1}
private def colors (_ : Fin 3) (_ : Unit) : Fin 2 := 1
private def x (_ : Fin 3) : Unit × Fin 2 := ((), 1)

private noncomputable def entry (n : ℕ) : ℚ :=
  (∑ ρ : Fin n, ∏ v ∈ insert (2 : Fin 3) S,
    degenerationFactor n 2 2 0 colors v (x v) ρ).coeff 12

-- At q the cubic coefficient of every three-node basis polynomial vanishes.
example : entry 3 = 0 := by
  unfold entry
  have hzero (ρ : Fin 3) : degenerationFactor 3 2 2 0 colors 2 (x 2) ρ = 0 := by
    rw [degenerationFactor, ite_eq_left rfl, missingMoment (by decide)]
    simp
  simp only [prod_insert (show (2 : Fin 3) ∉ S by decide), hzero, zero_mul,
    sum_const_zero, Polynomial.coeff_zero]

example : entry 4 = 1 := by
  unfold entry
  rw [SampledColors.indicator (show (2 : Fin 3) ∉ S by decide) (show (0 : Fin 3) ∈ S by decide)
    colors x (fun _ _ _ _ => rfl) (by decide) (by decide) (by decide)]
  simp [colors, x]

end TwoColors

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
      (``filterAt, [``visibleMoments, ``visibleBelow, ``quadratic_exponent_eq])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
