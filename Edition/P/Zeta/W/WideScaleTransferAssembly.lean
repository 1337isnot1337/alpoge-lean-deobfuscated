/- Reading edition
Defines the wide-scale transfer proposition for defect-vanishing data and proves it by
combining auxiliary scale estimates with explicit threshold constants.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.ScaleParameterInequalityLemmas
public import P.Zeta.P.ParameterChoiceForStacking
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.S.ShearedOrthogonalityInputs
public import P.Zeta.W.WidePreimageAsympMonotonicity
public import P.Zeta.S.ScalingTailErrorAbsorption
public import P.Zeta.F.FilteredShiftedRadiusMonotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams
open AuxiliaryTheory.PrimeCoordinates.Locality ZetaTheory.StackingParameterChoice

def WideScaleTransferStatement : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' sizeFactor5 : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero sizeFactor5]
    {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ R' : ℕ}
    {Θ radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ →
    (sizeFactor5 : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * sizeFactor5 ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ gradedFamily3 : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁' ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (gradedFamily3 x)) →
    ∀ ε : ℝ, Le liftAdd (stackScaledComap (β := β) s.y) (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData) ε →
      Le liftAdd (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (threePointCombination h sizeFactor5 R' (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData))
        (ε + (C₀ * PrimePowerApproximation.lowDigitSum sc 8 + C₀ * Real.sqrt (segmentDegree β r + 1) * o + C₀ * deltaR +
          C₀ * (segmentDegree β r + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))

set_option maxHeartbeats 800000 in
theorem pair_compatibility : WideScaleTransferStatement := by
  obtain ⟨offsetConst, hA⟩ := exists_constant_stacking_bound
  obtain ⟨constC, hCSpec, hCMul⟩ := LogEstimates2.exists_filtered_coordinate_bound
  refine ⟨max offsetConst 2, 20 * constC + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' sizeFactor5 _ _ _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ R'
    Θ radius3 US zc hN hT s hq hqAux11 hRadiusLe7 hz hOneLeZ5 hR₀ hScaleBound35 hS₁ hD scaleData hqSpec hWeightBound2 hQOnePrimeLeQ hqBound7 hLogProdLe hRPrimeLower hRPrimeUpper gradedFamily3 hFamilySpec11
    ε hε
  have env := scaleData.env
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  by_cases hSizeNonneg3 : Fintype.card (GridParameters Φ β r) = 0
  · have hE : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hSizeNonneg3
    rw [hSizeNonneg3, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X hX => ?_⟩
    have hA' : (fun o => liftAdd (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q') × WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => sizeFactor5)) ≃
        (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q) × WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := nondegenerate_comp_equiv hX E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSizeNonneg3
  have hTwoLeMax : 2 ≤ max offsetConst 2 := le_max_right _ _
  have hBetaPos := hN.betaPos
  have hBetaLeOne : β ≤ 1 := by linarith [hN.beta_le_one_twentieth]
  have hThetaTwenty : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hBetaPos]; linarith [hN.beta_le_one_twentieth]
    linarith [scaleData.hInvBetaLeTheta]
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) hTwoLeMax) env.powerBound2
  have hThetaLeSq : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hTwoThetaLe : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have hTLeH : sc.T ≤ h := le_trans (le_self_pow₀ hOneLeT (by omega)) env.threshold_le_half
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hTwoRLeRho : 2 * (r : ℝ) ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (segmentDegree β r : ℝ) := by unfold segmentDegree; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hBetaPos]
      have := mul_le_mul_of_nonneg_left hBetaLeOne (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  have hOneLeRho : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hρ]; linarith
  have hRhoSumLeT : (segmentDegree β r : ℝ) + 2 * r ≤ sc.T := by linarith [scaleData.hSizeLeTheta]
  have hRhoNonneg : (0 : ℝ) ≤ (segmentDegree β r : ℝ) := Nat.cast_nonneg _
  have hScaleDef : scaledHeight2 h = 7 / 5 * h := rfl
  have hScaleRhoPos : 0 < scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by
    rw [hScaleDef]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) hScaleRhoPos.le
  obtain ⟨t, htDef⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) := ⟨_, rfl⟩
  rw [← htDef] at ht
  have hTLeTValue : sc.T ≤ (t : ℝ) := by
    rw [ht, hScaleDef]
    have h1 := mul_le_mul_of_nonneg_left hOneLeRho hN.h_pos.le
    have h2 : 0 ≤ h * (shiftedLevelCount β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have htPosReal : (0 : ℝ) < (t : ℝ) := by linarith
  have htPos : 0 < t := by exact_mod_cast htPosReal
  have hQPrimePos : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have hQ1PrimePos : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ hOneLeT)
    have h2 := mul_le_mul_of_nonneg_right h1 hQPrimePos.le
    linarith
  have hq3 : 3 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (sizeFactor5 : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have hCastNonneg : (0 : ℝ) ≤ sizeFactor5 := Nat.cast_nonneg _
    calc 3 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (sizeFactor5 : ℝ) * sc.T ^ 4
        ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (sizeFactor5 : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * sizeFactor5 := by ring
      _ ≤ q₁' := hWeightBound2
  have hLogProdLe2 : Real.log (∏ _x : GridParameters Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ hQPrimePos.le hQPrimeLeQ _)
  have hAuxBound := add_le_T_rpow_inv100 hT hLogProdLe2 hLogProdLe
  have hLogQBound : Real.log q ≤ sc.T := by linarith [scaleData.valLeOne]
  have hLogQ1Bound : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log hQ1PrimePos hQOnePrimeLeQ) hLogQBound
  have hMod := asymp_monotone_wide_preimage (β := β) scaleData.lambdaNonneg scaleData.eNonneg2 s.mod
  have hPointsAbsLe : ∀ i : Fin 3, ∀ u : ℤ, some (threePoints i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [threePoints]
  have hPointsLe : ∀ i : Fin 3, Le liftAdd (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y))
      (coordinateSetoid (β := β) (some (threePoints i)) sizeFactor5 (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData))
      (ε + ((segmentDegree β r : ℝ) + 1) * e + ((segmentDegree β r : ℝ) + 1) * Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S +
        PrimePowerApproximation.lowDigitSum sc 5) := fun i =>
    coordinateSetoid_liftAdd_approx hT hN.one_le_r hRhoSumLeT _ _ hε hMod hqBound7 hqSpec hq3 hAuxBound env.hMLePow _ (hPointsAbsLe i)
  have hConstLeC : constC ≤ C := by linarith
  have hRadius2 := scaleData.oNonneg
  have hS1Nonneg : (0 : ℝ) ≤ S₁ := by linarith [hRadiusLe7.hBase3]
  have hApprox := mul_le_of_const_le_bound hCSpec hConstLeC (by linarith) (by linarith) hS1Nonneg hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have hMainBound : scaledHeight2 h * (shiftedLevelCount β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((segmentDegree β r : ℝ) + 1) + C * Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have hSizeEstimate2 := scaled_le_div_of_affine_bound hCSpec hConstLeC hScaleRhoPos (by linarith) hy0 (Nat.cast_nonneg R₀) hMainBound
  rw [← ht] at hSizeEstimate2
  have hDeltaRNonneg : 0 ≤ deltaR := le_trans (by have := hRadiusLe7.hBase3; positivity) hRadiusLe7.lo_le2
  have hSqrtTermNonneg : 0 ≤ constC * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + deltaR)) := by positivity
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos.le _
  have hPointsProp : ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (constC * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + deltaR)) + PrimePowerApproximation.lowDigitSum sc 6) := fun i =>
    filtered_shifted_mono_offset (hCMul hN s.rat hRadius2 hRadiusLe7 hz hOneLeZ5 hApprox hD hSizeEstimate2 i) (le_add_of_nonneg_right hLowDigitNonneg)
  have hGSqLeRatio : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ htPosReal, ht]
    have h1 : sc.G ^ 2 * (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) = scaledHeight2 h * (shiftedLevelCount β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) sizeFactor5 (StructuralData.stack fun x => (gradedFamily3 x).toStructuralData))
      ((R' : ℝ) / (t : ℝ)) (constC * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + deltaR)) + PrimePowerApproximation.lowDigitSum sc 6) := fun i =>
    filtered_shifted_mono_offset (FilteredShiftedMono.filteredShifted_mono_radius (hA hN (scaleData.mono (le_max_left _ _)) hLogQ1Bound gradedFamily3 hFamilySpec11 i) hGSqLeRatio)
      (le_add_of_nonneg_left hSqrtTermNonneg)
  have hInterp := TransferCertificate.saturated_le_of_le threePoints_injective admissiblePoint_threePoints (by norm_num) htPos hPointsLe hPointsProp hyR
  have hcard : (Fintype.card (GridParameters Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) := by
    simp [GridParameters, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (GridParameters Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact hSizeNonneg3 (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hSqrtLe : Real.sqrt ((segmentDegree β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1)
    linarith
  have hLowDigitSumLeEight : ∀ k, k ≤ 8 → PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    intro k hk
    unfold PrimePowerApproximation.lowDigitSum
    apply Real.rpow_le_rpow_of_exponent_le hOneLeT
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have hInvTLeLowDigitSum : 1 / (t : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    have h1 := two_div_add_error_le_low_digit_sum hT (le_refl (1 : ℝ)) (Real.one_le_rpow hOneLeT (by norm_num)) hTLeTValue
    have h2 : 0 ≤ ZeroEstimates.hKBound6 (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := error_terms_le_combined_bound (ε := ε) (κ := ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) (r₁ := (segmentDegree β r : ℝ) + 1)
    (sq := Real.sqrt ((segmentDegree β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (GridParameters Φ β r))) (o := o) (deltaR := deltaR)
    (t := (t : ℝ)) hCSpec scaleData.eNonneg2 scaleData.lambdaNonneg
    (Real.sqrt_nonneg _) (hLowDigitSumLeEight 5 (by norm_num)) (hLowDigitSumLeEight 6 (by norm_num)) hInvTLeLowDigitSum
    (Real.rpow_nonneg hTPos.le _) (by linarith) (Real.sqrt_nonneg _) hRadius2 hDeltaRNonneg hm1 hSqrtLe
  subst htDef
  unfold threePointCombination
  exact TransferCertificate.le_mono_error2 hInterp hfin

end ZetaTheory.SieveParams.WideScaleTransfer
