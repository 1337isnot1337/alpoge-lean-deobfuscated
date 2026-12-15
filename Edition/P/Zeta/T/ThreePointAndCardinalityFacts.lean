/- Reading edition
Shows the three special points have absolute value at most two, the ceiling ratio is at
least one, and bounds index-set cardinalities used in profile box norm estimates.
-/

module
public import P.Zeta.W.WeightRescalingDistanceTransfer
public import P.Zeta.W.WeightedFlagNormLowerBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem threePoints_abs_le_two (v : Fin 3) : ∀ u : ℤ, (some (threePoints v) : IntegralProjectivePoint) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [threePoints]

theorem one_le_ceil_ratio {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) : 1 ≤ segmentDegree β r := by
  unfold segmentDegree
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.betaPos
  linarith

theorem wide_scale_parameters_card_lower_bounds {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (GridParameters Φ β r) ∧
      (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by
  have h1 := one_le_ceil_ratio hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (GridParameters Φ β r) = Fintype.card Φ * (r + 1) * (segmentDegree β r + 1) := by
    simp [GridParameters, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : segmentDegree β r + 2 * r ≤ Fintype.card (GridParameters Φ β r) := by
      rw [hc]
      have : (r + 1) * (segmentDegree β r + 1) ≤ Fintype.card Φ * (r + 1) * (segmentDegree β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem profile_box_norm_estimate {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {modulus7 Q : ℕ} [NeZero modulus7] [NeZero Q] (hN : ParameterSet h η β r k₀) (hScaled8 : PrimePowerApproximation.isAdmissible2 sc)
    (hM : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))
    (vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((WeightRescalingTransfer.normalizedWeight h η β r k₀ x).toBoundedStep h η)) {δ : ℝ}
    (hControlledApprox : ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily) δ)
    (hQ : 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (hLogBound28 : Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)
    (hX : Uniform2 X) :
    Real.sqrt (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) -
        PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) - δ / (shiftedLevelCount β r : ℝ) ≤
      norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X) := by
  obtain ⟨hnm, hρ⟩ := wide_scale_parameters_card_lower_bounds (Φ := Φ) hN
  have hOneLeT : (1 : ℝ) ≤ sc.T := by
    have hOneLeTenPow : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact hOneLeTenPow.trans hScaled8.1
  have hWeightProductBound : 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ modulus7 := by
    refine le_trans ?_ hQ
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [hThreePowLeFourPow, hp]
  have hl := sqrt_weighted_energy_sub_le_flag_norm (w := w) (Φ := Φ × Fin (r + 1)) (m := segmentDegree β r) (Q := modulus7) (Q' := Q) hScaled8
    (some (threePoints v)) (threePoints_abs_le_two v) (2 * r : ℝ≥0) (hρ.trans hM) vanishingFamily hWeightProductBound hQ' hLogBound28 hM X hX
  have hsum : (∑ α : GridParameters Φ β r, ((((segmentDegree β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      crossEnergy sc.n ((WeightRescalingTransfer.normalizedWeight h η β r k₀ α).toBoundedStep h η) ((WeightRescalingTransfer.normalizedWeight h η β r k₀ α).toBoundedStep h η)) =
      (shiftedLevelCount β r : ℝ) ^ 2 * ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
        ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← crossEnergy_smul_smul2, ← WeightRescalingTransfer.to_bounded_step_smul, WeightRescalingTransfer.smul_normalized_weight_eq_wide_weight hN x, WeightRescalingTransfer.to_bounded_step_smul, crossEnergy_smul_smul2]
    simp
  rw [hsum] at hl
  have hFactorPos : (0 : ℝ) < shiftedLevelCount β r := by
    have := one_le_ceil_ratio hN
    unfold shiftedLevelCount
    exact_mod_cast (by omega : 0 < segmentDegree β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hFactorPos.le] at hl
  have hE := GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0) hControlledApprox X hX
  have hDistTriangle := dist_triangle ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
      (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)).Y X)
    ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
      (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))).Y X) 0
  rw [dist_comm] at hE
  have hNormFromZeroEq : norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X) =
      (shiftedLevelCount β r : ℝ)⁻¹ * norm2 ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
        (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))).Y X) := by
    change norm2 (((shiftedLevelCount β r : ℝ≥0))⁻¹ • _) = _
    rw [normOf_smul]
    simp
  rw [hNormFromZeroEq]
  unfold norm2 at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (shiftedLevelCount β r : ℝ)⁻¹ := inv_pos.2 hFactorPos
  have key : (shiftedLevelCount β r : ℝ) * Real.sqrt (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
      ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) - PrimePowerApproximation.lowDigitSum sc 5 - δ ≤
      dist ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
        (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hFactorPos.ne', one_mul] at this
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower
