/- Reading edition
Constructs nondegenerate modular approximations preserving independence and bounds
disagreement probabilities for bounded shifts and sums of two jointly nondegenerate
variables.
-/

module
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_indep_approximate_shift_reduction {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {Δ : Type} {Z : SampleDomain → Δ}
    (hXZ : Indep X Z) (integerShift : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(integerShift c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ (m : ℝ) / q ∧
      prob (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod m) ≠ project2 m (lift2 (shift2 X (integerShift ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, hResidueWitness⟩ := exists_nondegenerate_mod_approx2 (m := m) hX
  obtain ⟨E, hEAux14, hEIndep, hCouplingErrorLe2⟩ := TowerApproximation.exists_indep_coupling_le_error (V := project2 m (lift2 X)) hXZ
    (fun ω ω' h => by simp only [project2, lift2, h]) hResidueWitness.exists_uniform_multiplier_of_lifts
  have hIndepEZ : Indep E Z := FiniteProbability.indep_of_determined_left (Y := E) hEIndep (fun ω ω' h => congrArg Prod.fst h)
  have hE : prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ (m : ℝ) / q := le_trans hCouplingErrorLe2 hResidueWitness.2
  refine ⟨E, hEAux14, hIndepEZ, hE, ?_⟩
  have hw := AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hX (FiniteProbability.indep_of_determined_right (Y := integerShift ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E ω ≠ project2 m (lift2 X) ω)
    (C := fun ω => lift2 (shift2 X (integerShift ∘ Z)) ω ≠ lift2 X ω + (integerShift ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [project2] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem exists_pair_shift_approximation {q q' : ℕ} [NeZero q] [NeZero q'] {X : SampleDomain → ZMod q} {Y' : SampleDomain → ZMod q'}
    (hXY : Uniform2 (pair2 X Y')) (m : ℕ) [NeZero m] :
    ∃ E Ehat : SampleDomain → ZMod m, Uniform2 (pair2 E Ehat) ∧ prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ (m : ℝ) / q ∧
      prob (fun ω => Ehat ω ≠ project2 m (lift2 Y') ω) ≤ (m : ℝ) / q' ∧
      prob (fun ω => E ω + Ehat ω ≠ project2 m (lift2 (shift2 X (lift2 Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  obtain ⟨F₀, hF₀⟩ := exists_nondegenerate_mod_approx2 (m := m) hY
  obtain ⟨Ehat, hEhatLaw, hEhatIndep, hCouplingError⟩ := TowerApproximation.exists_indep_coupling_le_error (V := project2 m (lift2 Y')) hIndepXY.symm
    (fun ω ω' h => by simp only [project2, lift2, h]) hF₀.exists_uniform_multiplier_of_lifts
  obtain ⟨E₀, hResidueWitness⟩ := exists_nondegenerate_mod_approx2 (m := m) hX
  obtain ⟨E, hEAux14, hEIndep, hCouplingErrorLe2⟩ := TowerApproximation.exists_indep_coupling_le_error (V := project2 m (lift2 X)) hEhatIndep.symm
    (fun ω ω' h => by simp only [project2, lift2, h]) hResidueWitness.exists_uniform_multiplier_of_lifts
  have hind : Indep E Ehat :=
    FiniteProbability.indep_of_determined_right (Y := Ehat) (FiniteProbability.indep_of_determined_left (Y := E) hEIndep (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ (m : ℝ) / q := le_trans hCouplingErrorLe2 hResidueWitness.2
  have hMismatchLeRatio : prob (fun ω => Ehat ω ≠ project2 m (lift2 Y') ω) ≤ (m : ℝ) / q' := le_trans hCouplingError hF₀.2
  refine ⟨E, Ehat, nondegenerate_pair_iff.2 ⟨hEAux14, hEhatLaw, hind⟩, hE, hMismatchLeRatio, ?_⟩
  have hw := AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hX (FiniteProbability.indep_of_determined_right (Y := lift2 Y') hIndepXY (fun ω ω' h => by simp only [lift2, h]))
    (fun ω => by rw [abs_of_nonneg (TowerApproximation.integer_lift_nonneg Y' ω)]; exact TowerApproximation.integer_lift_le_modulus Y' ω)
  have h2 : prob (fun ω => Ehat ω ≠ project2 m (lift2 Y') ω ∨ lift2 (shift2 X (lift2 Y')) ω ≠ lift2 X ω + lift2 Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (FiniteProbability.event_measure_le_add_of_imp_or (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add hMismatchLeRatio hw)
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E ω ≠ project2 m (lift2 X) ω)
    (C := fun ω => Ehat ω ≠ project2 m (lift2 Y') ω ∨ lift2 (shift2 X (lift2 Y')) ω ≠ lift2 X ω + lift2 Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [project2] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end ZeroEstimates
