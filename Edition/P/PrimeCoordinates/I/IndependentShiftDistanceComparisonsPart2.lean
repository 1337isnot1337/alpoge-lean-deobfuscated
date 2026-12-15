/- Reading edition
Compares tower points after integer shifts divisible by a prime power or by negated prime
lifts, finding independent replacements and bounding the resulting distances by multiples
of δ plus one.
-/

module
public import P.PrimeCoordinates.S.ScaleParameterSetConstraintsPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.T.TowerParameterBoundsAtGoodPrimesPart2
public import P.PrimeCoordinates.D.DigitCarryShiftDistanceBoundsPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
  {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} (hS : TaggedSlotIndex T j δ yo)
  (hP : ApproxPrimeShift T s j δ q' yo)
  (eventually_sizeParams_of_large_radius : ∀ Y : SampleDomain → ZMod q', Uniform2 Y →
    ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ prob (fun ω => E ω ≠ project2 _ (lift2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP eventually_sizeParams_of_large_radius
theorem _root_.ArithmeticCore.Scales.exists_independent_shift_comparison {Δ : Type} {X₁ : SampleDomain → ZMod q} {A : SampleDomain → Δ} {Z : SampleDomain → ℤ} (hX : Uniform2 X₁) (hi : Indep X₁ A)
    (hDataZ : determinedBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hRatioLeInvPow : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : SampleDomain → ZMod q) (E : SampleDomain → ZMod (p ^ n)), Uniform2 X ∧ Uniform2 E ∧ Indep X (pair2 E A) ∧ Indep E (pair2 X₁ A) ∧
      dist (yo (shift2 X₁ fun ω => p * Z ω) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z))
        (yo X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E) (yo X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := exists_nondegenerate_indep (ZMod q') (hX.1.pair2 hi.2.1)
  obtain ⟨E₀, hEZero, hEZeroSpec⟩ := eventually_sizeParams_of_large_radius Y hY
  obtain ⟨E, hE, hIndep37, hCouplingBound⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) (lift2 Y)) iY (by prove_determined_by) hEZero
  have hat := hCouplingBound.trans hEZeroSpec
  have hXIndepEYA : Indep X₁ (pair2 (pair2 E Y) A) := (hIndep37.box_assoc2 hi).2
  obtain ⟨hNondegX, iX⟩ := nondegenerate_indep_integer_shift (V := fun ω => -(p * lift2 Y ω)) hX hXIndepEYA (by prove_determined_by)
  set X := shift2 X₁ fun ω => -(p * lift2 Y ω) with hDef8
  have hYIndepA : Indep Y A := indep_of_determined_right iY (snd_factors_through_pair _ _)
  have hEIndepXA : Indep E (pair2 X₁ A) := indep_of_determined_left hIndep37 (fst_factors_through_pair _ _)
  obtain ⟨hShiftYNondeg, -⟩ := nondegenerate_indep_integer_shift hY hYIndepA hDataZ
  obtain ⟨hShiftENondeg, -⟩ := nondegenerate_indep_integer_shift hE (indep_of_determined_right hEIndepXA (snd_factors_through_pair _ _)) hDataZ
  have wrap := (shift_wraparound_prob_le hY (indep_of_determined_right hYIndepA hDataZ) hm).trans hRatioLeInvPow
  obtain ⟨roundedAverage, hRoundedFour⟩ := h.exists_rounded_average 4
  obtain ⟨-, hRoundedThree⟩ := h.exists_rounded_average 3
  have hShiftYDetermined : determinedBy (shift2 Y Z) (pair2 (pair2 E Y) A) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e
    simp only [shift2, e.1.2, hDataZ ω ω' e.2]
  have hShiftErrorBound : PrimePowerApproximation s (shift2 E Z) (lift2 (shift2 Y Z)) := by
    refine ⟨hShiftENondeg, (event_measure_le_add_of_imp_or hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [project2, not_not] at h₁ h₂ ⊢
    rw [h₂, shift2, h₁, Int.cast_add]
  have hShiftedCase := hP X (shift2 Y Z) (shift2 E Z) (nondegenerate_pair_linear_forms hNondegX hShiftYNondeg (indep_of_determined_right iX hShiftYDetermined)) hShiftErrorBound
  have hOriginalCase := hP X Y E (nondegenerate_pair_linear_forms hNondegX hY (indep_of_determined_right iX (by prove_determined_by))) ⟨hE, hat.trans (by linarith)⟩
  have back : (shift2 X fun ω => p * lift2 Y ω) = X₁ := funext fun ω => by simp [hDef8, shift2]
  rw [back] at hOriginalCase
  refine ⟨X, E, hNondegX, hE, indep_of_determined_right iX (by prove_determined_by), hEIndepXA, ?_, hOriginalCase⟩
  have u₁ := (nondegenerate_indep_integer_shift (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hDataZ ω ω' e]).1
  have secondVolume := (nondegenerate_indep_integer_shift (V := fun ω => p * lift2 (shift2 Y Z) ω) hNondegX iX fun ω ω' e => by
    simp only [lift2, hShiftYDetermined ω ω' e]).1
  have up := controlled_approx_of_same_point h.two_le_J hq hS.eqv hS.up u₁ secondVolume ((prob_mono fun ω hNotMem hw => hNotMem (by
    simp only [shift2, hDef8] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.four_mul_scale_bound_le_one h.upper_scale_bounds.2
  have := dist_box_le_right (yo (shift2 X₁ fun ω => p * Z ω)) (yo (shift2 X fun ω => p * lift2 (shift2 Y Z) ω))
    (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z))
  linarith [dist_triangle (yo (shift2 X₁ fun ω => p * Z ω) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z))
    (yo (shift2 X fun ω => p * lift2 (shift2 Y Z) ω) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z))
    (yo X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j (shift2 E Z))]
include hj
theorem _root_.ArithmeticCore.Scales.dist_prime_power_shift_le {m : ℝ} (hRatioLeInvPow : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (shift2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hLow2 : determinedBy (fun ω => V ω / p) V := by prove_determined_by
  obtain ⟨X, E, -, hRep11, -, hIndep37, d₁, d₀⟩ := ArithmeticCore.Scales.exists_independent_shift_comparison h hq hS hP eventually_sizeParams_of_large_radius hX hi hLow2 small hRatioLeInvPow
  have hGShiftEq : T.G j (shift2 E fun ω => V ω / p) = T.G j E := by
    refine T.G_eq_of_congr j hj.le _ _ (nondegenerate_indep_integer_shift hRep11 (indep_of_determined_right hIndep37 (snd_factors_through_pair _ _)) hLow2).1 hRep11 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [shift2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [hGShiftEq, div] at d₁
  have symmetric2 := T.up_symmetric j hj.le
  have cancel := (dist_box_and_assoc_of_indep hIndep37 ((symmetric2.outputNode E hRep11).smul (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)) (fixed_smul_of_determined_by symmetric2.eqv hRep11 (factors_through_self _) _)
    ((hS.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_indep_integer_shift hX hi (factors_through_self V)).1).mono (by prove_determined_by)) ((hS.eqv.perm_apply_eq_of_fixes_torsion hX).mono (fst_factors_through_pair _ _))).1
  rw [← cancel, box_comm _ (yo (shift2 X₁ V)), box_comm _ (yo X₁)]
  linarith [dist_triangle_right (yo (shift2 X₁ V) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E) (yo X₁ ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E)
    (yo X ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E)]
theorem _root_.ArithmeticCore.Scales.dist_neg_prime_lift_shift_box_le (hRatioLeInvPow : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : SampleDomain → ZMod q} {E' : SampleDomain → ZMod (p ^ n)}
    (hu : Uniform2 (pair2 X₁ E')) : dist (yo (shift2 X₁ fun ω => -(p * lift2 E' ω)) ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E')
      (yo X₁ ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, hNondegEPrime, hi⟩ := nondegenerate_pair_iff.1 hu
  have hLow2 : determinedBy (fun ω => -lift2 E' ω) E' := by prove_determined_by
  obtain ⟨X, E, hNondegX, hRep11, iX, hIndep37, d₁, d₀⟩ := ArithmeticCore.Scales.exists_independent_shift_comparison h hq hS hP eventually_sizeParams_of_large_radius hX hi hLow2
    (m := (p : ℝ) ^ n) (fun ω => by simpa using abs_integerLift_le_modulus E' ω) hRatioLeInvPow
  simp only [mul_neg] at d₁
  set R := upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam
  have symmetric2 := T.up_symmetric j hj.le
  have hEIndepEPrime : Indep E E' := indep_of_determined_right hIndep37 (snd_factors_through_pair _ _)
  obtain ⟨uD, hShiftIndepEPrime⟩ := nondegenerate_indep_integer_shift hRep11 hEIndepEPrime hLow2
  have hScaledGOutput : ∀ {L}, Uniform2 L → InFixedPolar (R • T.G j L) := fun hL => (symmetric2.outputNode _ hL).smul R
  have hScaledGFixed : ∀ {L}, Uniform2 L → Invariant2 L (R • T.G j L) := fun hL => fixed_smul_of_determined_by symmetric2.eqv hL (factors_through_self _) R
  have flat : R • T.G j (shift2 E fun ω => -lift2 E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.G_le_self j hj.le _ _ (nondegenerate_pair_linear_forms uD hNondegEPrime hShiftIndepEPrime)
    rw [show (fun ω => shift2 E (fun ω => -lift2 E' ω) ω + E' ω) = E from funext fun ω => by simp [shift2, integer_lift_cast_eq]] at this
    rw [← smul_box, ← smul_box, this]
  have move : ∀ {X₂ : SampleDomain → ZMod q}, Uniform2 X₂ → Indep E (pair2 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (shift2 E fun ω => -lift2 E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} secondVolume i₂ => by
    have hFstAux := (hS.eqv.perm_apply_eq_of_fixes_torsion secondVolume).mono (fst_factors_through_pair X₂ E')
    have fb := (hScaledGFixed hNondegEPrime).mono (snd_factors_through_pair X₂ E')
    have i₃ := (nondegenerate_indep_integer_shift hRep11 i₂ (determined_by_trans hLow2 (snd_factors_through_pair _ _))).2
    constructor
    · rw [box_comm (yo X₂), ← (dist_box_and_assoc_of_indep i₃ (hScaledGOutput uD) (hScaledGFixed uD) hFstAux fb).2, box_interchange_of_indep i₃ (hScaledGOutput uD) (hScaledGFixed uD) hFstAux fb, flat,
        box_interchange_of_indep i₂ (hScaledGOutput hRep11) (hScaledGFixed hRep11) hFstAux fb]
    · rw [box_comm (yo X₂), ← (dist_box_and_assoc_of_indep i₂ (hScaledGOutput hRep11) (hScaledGFixed hRep11) hFstAux fb).2]
  have u₁ := (nondegenerate_indep_integer_shift (V := fun ω => -(p * lift2 E' ω)) hX hi (by prove_determined_by)).1
  have i₁ : Indep E (pair2 (shift2 X₁ fun ω => -(p * lift2 E' ω)) E') := indep_of_determined_right hIndep37 (by prove_determined_by)
  have hEIndepXEPrime : Indep E (pair2 X E') := (iX.box_assoc2 hEIndepEPrime).2
  have e₁ := (dist_box_le_right _ _ (R • T.G j E')).trans d₁
  have e₀ := (dist_box_le_right _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move hNondegX hEIndepXEPrime).1] at e₁
  rw [(move hX hIndep37).2, (move hNondegX hEIndepXEPrime).2] at e₀
  have fb := (hScaledGFixed hNondegEPrime).mono (snd_factors_through_pair X₁ E')
  rw [← (dist_box_and_assoc_of_indep hIndep37 (hScaledGOutput hRep11) (hScaledGFixed hRep11) (fixed_box ((hS.eqv.perm_apply_eq_of_fixes_torsion u₁).mono (by prove_determined_by)) fb)
    (fixed_box ((hS.eqv.perm_apply_eq_of_fixes_torsion hX).mono (fst_factors_through_pair _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
