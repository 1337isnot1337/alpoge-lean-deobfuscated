/- Reading edition
Defines level weights (D − l + r)/(D − l + 2r) and proves that admissible decreasing step
families with sections at a large modulus admit weighted sections controlling the rescaled
wide preimage.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.S.ScaledEnergyAndRoundingSupport
public import P.Zeta.W.WidePreimageEvaluation
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.StepFamilyLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def shiftedLevelWeight (β : ℝ) (r : ℕ) (l : Fin (segmentDegree β r + 1)) : ℝ≥0 :=
  ((segmentDegree β r - l + r : ℕ) : ℝ≥0) / (((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def scaledStepFamily2 {Φ : Type} (h η β : ℝ) (r : ℕ) (stepFamily : Φ × Fin (r + 1) → WeightSystem) : GridParameters Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => shiftedLevelWeight β r x.2 • (stepFamily x.1).toBoundedStep h η

theorem exists_lifted_weighted_sections : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem} {Q : ℕ} [NeZero Q],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    radius3 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.VanishingWeights sc Q ((stepFamily α).toBoundedStep h η),
      ∃ cell2 : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q (scaledStepFamily2 h η β r stepFamily x),
        ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
          (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) cell2)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily Q _ hN hR hQLeAux hle _ hlo hhi J
  have hWeightsLeOne : ∀ l : Fin (segmentDegree β r + 1), shiftedLevelWeight β r l ≤ 1 := fun l => by
    unfold shiftedLevelWeight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ segmentDegree β r - (l : ℕ) + 2 * r by omega)
  have hScaledStep : ∀ x : GridParameters Φ β r, (shiftedLevelWeight β r x.2 • stepFamily x.1).withinBounds r k₀ (logTwoIndex η) := fun x =>
    ScaledProfileEstimates.smul_preserves_profile_bounds hN (i := x.1.2) _ (hWeightsLeOne x.2) (hQLeAux x.1) (hle x.1)
  have hWideNonempty : ∀ x : GridParameters Φ β r, Nonempty (w.VanishingWeights sc Q (scaledStepFamily2 h η β r stepFamily x)) := fun x => by
    have hs := (hR.exists_good_modulus _ (hScaledStep x)).1 Q hlo hhi
    rw [ScaledProfileEstimates.toBoundedStep_smul] at hs
    exact hs
  refine ⟨fun x => (hWideNonempty x).some, ?_⟩
  set cell2 : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q (scaledStepFamily2 h η β r stepFamily x) := fun x => (hWideNonempty x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.one_le_r
  have hScaleNeZero : (shiftedLevelCount β r : ℝ≥0) ≠ 0 := by
    unfold shiftedLevelCount; exact_mod_cast (show segmentDegree β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (segmentDegree β r + 1), (shiftedLevelCount β r : ℝ≥0) * levelFraction β r l = ((segmentDegree β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold levelFraction; rw [mul_div_cancel₀ _ hScaleNeZero]
  have hd : ∀ l : Fin (segmentDegree β r + 1),
      (((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * shiftedLevelWeight β r l = ((segmentDegree β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold shiftedLevelWeight; rw [mul_div_cancel₀]; positivity
  have hScaledApprox : ∀ x : GridParameters Φ β r,
      ControlledApprox (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0) * levelFraction β r x.2) (J x.1).toRationalApproximantFamily.toStructuralData)
        (StructuralData.smul ((((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (cell2 x).toRationalApproximantFamily.toStructuralData)
        (2 * (shiftedLevelCount β r : ℝ) * s) := fun x X hX => by
    have hcd : ((shiftedLevelCount β r : ℝ≥0) * levelFraction β r x.2) • (stepFamily x.1).toBoundedStep h η =
        ((((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • scaledStepFamily2 h η β r stepFamily x := by
      show _ = _ • (shiftedLevelWeight β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (ScaledProfileEstimates.dist_smul_le_of_smul_weights_eq (J x.1) (cell2 x) _ _ hcd hX).trans ?_
    have h1 : (((shiftedLevelCount β r : ℝ≥0) * levelFraction β r x.2 : ℝ≥0) : ℝ) ≤ shiftedLevelCount β r := by
      rw [hc]; unfold shiftedLevelCount; push_cast; exact_mod_cast (show segmentDegree β r - (x.2 : ℕ) + r ≤ segmentDegree β r + 2 * r by omega)
    have h2 : ((((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ shiftedLevelCount β r := by
      have h2' : ((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (shiftedLevelCount β r : ℝ) := by
        unfold shiftedLevelCount; exact_mod_cast (show segmentDegree β r - (x.2 : ℕ) + 2 * r ≤ segmentDegree β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : SampleDomain → GridParameters Φ β r → ZMod Q, Uniform2 X →
      (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))).Y X =
        (StructuralData.stack fun x : GridParameters Φ β r =>
          StructuralData.smul ((shiftedLevelCount β r : ℝ≥0) * levelFraction β r x.2) (J x.1).toRationalApproximantFamily.toStructuralData).Y X := fun X hX => by
    show (shiftedLevelCount β r : ℝ≥0) • _ = _
    rw [ModulusBounds3.wide_preimage_box_eval _ X hX]
    show (shiftedLevelCount β r : ℝ≥0) • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [ZeroEstimates.smul_box_sum]
    refine finsetBoxSum_congr fun x _ => ?_
    show (shiftedLevelCount β r : ℝ≥0) • (levelFraction β r x.2 • _) = ((shiftedLevelCount β r : ℝ≥0) * levelFraction β r x.2) • _
    rw [mul_smul]
  have hTwoSLeLowDigitSum : 2 * s ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    have hTPos : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.prime_power_scale_of_bounds.2.2
    have hFourHundredLeT : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.prime_power_scale_of_bounds.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have hNegPowMulT : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add hTPos, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add hTPos]; norm_num
      have hTLeRpow : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos hTPos _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.tPowInvPos; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [hNegPowMulT]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (hFourHundredLeT.trans hTLeRpow) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.tPowInvPos; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold PrimePowerApproximation.lowDigitSum
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (TransferCertificate.ControlledApprox.stack hScaledApprox X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ shiftedLevelCount β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (GridParameters Φ β r) : ℝ) * (2 * (shiftedLevelCount β r : ℝ) * s) ^ 2 =
      (2 * (shiftedLevelCount β r : ℝ) * s) ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (shiftedLevelCount β r : ℝ) * s * Real.sqrt (Fintype.card (GridParameters Φ β r))
      = (shiftedLevelCount β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by ring
    _ ≤ (shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by gcongr

end ZetaTheory.SieveParams.StepFamilyLift
