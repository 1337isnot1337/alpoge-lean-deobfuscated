/- Reading edition
States a wide-scale error bound collecting digit sum, η√(rΘ), o and approximation error
terms, and proves it by combining dyadic parameter and uniform theta estimates.
-/

module
public import P.Zeta.T.ThreePointComparisonBound
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.W.WideScaleTransferAssembly
public import P.Zeta.I.IntermediateScaleModuliChoice
public import P.Zeta.M.ModularShiftAssociativityCount
public import P.Zeta.S.ScalingTailErrorAbsorption
public import P.Zeta.W.WidePreimageStackApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def wideErrorAssemblyClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ : ℕ} {Θ radius3 US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ segmentDegree β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
      Le liftAdd (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (StructuralData.stack fun x => (ζ x).toStructuralData)
        ((8 * δ₁ + C * PrimePowerApproximation.lowDigitSum sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (segmentDegree β r + 1) * o + C * deltaR +
          C * (segmentDegree β r + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))

theorem wide_error_assembly : wideErrorAssemblyClaim := by
  obtain ⟨dyadicParameterFactor, wThreshold, hW⟩ := WideScaleTransfer.wide_preimage_stack_bound
  obtain ⟨sumFamilyFactor, uniformThetaSelfBound, hL⟩ := WideScaleTransfer.pair_compatibility
  obtain ⟨cLift, routeSlots, hU⟩ := three_point_compare
  obtain ⟨c, hc₀, hZero⟩ := WideScaleTransfer.exists_intermediate_scale_moduli (max 1 (max dyadicParameterFactor (max sumFamilyFactor cLift)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |wThreshold| + |uniformThetaSelfBound| + |routeSlots| + 1 := ⟨_, rfl⟩
  have hKW : wThreshold ≤ K := by linarith [le_abs_self wThreshold, abs_nonneg uniformThetaSelfBound, abs_nonneg routeSlots]
  have hKL : uniformThetaSelfBound ≤ K := by linarith [le_abs_self uniformThetaSelfBound, abs_nonneg wThreshold, abs_nonneg routeSlots]
  have hKU : routeSlots ≤ K := by linarith [le_abs_self routeSlots, abs_nonneg uniformThetaSelfBound, abs_nonneg wThreshold]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg routeSlots, abs_nonneg uniformThetaSelfBound, abs_nonneg wThreshold]
  refine ⟨c, max uniformThetaSelfBound (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ Θ radius3 US zc q₂ _
    hN hT s hq hqAux11 hRadiusLe7 hz hOneLeZ5 hR₀ hScaleBound35 hS₁ hD scaleData hLogSumLe7 hq₂ hWeight hqBound7 hLogProdLe ζ hζ
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hDyadicFactorLeC : dyadicParameterFactor ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have hSumFactorLeC : sumFamilyFactor ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : cLift ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨qZero, q₁', R', hQZeroPos, hQOnePrimePos, hQOnePrimeLe, hRPrimePos, hQTwoPrimePos, hQOnePrimeLeQOne, hQTwoLeQOnePrime, hRPrimeLower, hRPrimeUpper⟩ :=
    hZero hN scaleData (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ hWeight
  haveI : NeZero qZero := ⟨hQZeroPos.ne'⟩
  haveI : NeZero q₁' := ⟨hQOnePrimePos.ne'⟩
  have hSizeW := scaleData.mono hDyadicFactorLeC
  have hSizeL := scaleData.mono hSumFactorLeC
  have hSizeMono := scaleData.mono hcU
  have hLiftAtZero : ScaleConditions2 cLift Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 :=
    { env := hSizeMono.env, hSizeLeTheta := hSizeMono.hSizeLeTheta, valLeOne := hSizeMono.valLeOne, scaled_bound_le := hSizeMono.scaled_bound_le,
      hInvBetaLeTheta := hSizeMono.hInvBetaLeTheta, r_le := hSizeMono.r_le, exists_good_modulus := hSizeMono.exists_good_modulus, hRadiusLeLo := hSizeMono.hRadiusLeLo,
      hRadiusLe4 := hSizeMono.hRadiusLe4, hUAddLogLeUS := hSizeMono.hUAddLogLeUS, hUSLe := hSizeMono.hUSLe, hULower8 := hSizeMono.hULower8,
      log_h_le_log_mul := hSizeMono.log_h_le_log_mul, hRadiusAddLeUS := hSizeMono.hRadiusAddLeUS, card_le := hSizeMono.card_le, hLeThetaSq := hSizeMono.hLeThetaSq,
      firstNonneg := le_rfl, deltaNonneg := le_rfl, oNonneg := le_rfl, eNonneg2 := le_rfl, lambdaNonneg := le_rfl }
  have hq2Pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hQOnePrimeRealPos : (0 : ℝ) < q₁' := Nat.cast_pos.mpr hQOnePrimePos
  have hQZeroRealPos : (0 : ℝ) < qZero := Nat.cast_pos.mpr hQZeroPos
  have hQOnePrimeCastLeQOne : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)) hQOnePrimeLeQOne
  have hQOneLeQ : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)) s.qBound2
  have hQOnePrimeLeQ : (q₁' : ℝ) ≤ q := le_trans hQOnePrimeCastLeQOne hQOneLeQ
  have hQOnePrimeMulPowLe : (q₁' : ℝ) * sc.T ^ dyadicParameterFactor ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) hQOnePrimeLeQOne
  have hZcLeLogQOnePrime : zc ≤ Real.log q₁' := le_trans hLogSumLe7 (Real.log_le_log hq2Pos hQTwoLeQOnePrime)
  have hLogQOnePrimeLeZ : Real.log q₁' ≤ z := le_trans (Real.log_le_log hQOnePrimeRealPos hQOnePrimeLeQ) hz
  have hLogQOnePrimeLeUS : Real.log q₁' ≤ US := by
    have h1 := scaleData.hUAddLogLeUS
    have h2 := scaleData.hULower8
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
    have h4 := Real.rpow_nonneg hTPos.le (1 / 2000 : ℝ)
    linarith
  have hExistsApproximation : ∀ x : GridParameters Φ β r,
      ∃ ζ' : CellStableFamily w sc q₁' ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ' := fun x =>
    (scaleData.exists_good_modulus (averagedExcessFamily (β := β) h η k₀ x) (withinBounds_averagedWeight hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' hZcLeLogQOnePrime hLogQOnePrimeLeUS
  choose gradedFamily3 hFamilySpec11 using hExistsApproximation
  by_cases hSizeNonneg3 : Fintype.card (GridParameters Φ β r) = 0
  · haveI : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hSizeNonneg3
    have hsub : ∀ a b : (∀ _x : GridParameters Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [hSizeNonneg3, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have hWApplied := hW hN s hSizeW hz hQOnePrimeMulPowLe hZcLeLogQOnePrime hqBound7 gradedFamily3 hFamilySpec11
  have hLApplied := hL (max uniformThetaSelfBound (8 * K)) (le_max_left _ _) hN hT s hq hqAux11 hRadiusLe7 hz hOneLeZ5 hR₀ hScaleBound35 hS₁ hD hSizeL hRPrimePos
    hQTwoPrimePos hQOnePrimeLeQ hqBound7 hLogProdLe hRPrimeLower hRPrimeUpper gradedFamily3 hFamilySpec11 _ hWApplied
  have hUle := hU hN hLiftAtZero hQTwoPrimePos hQOnePrimeLe hZcLeLogQOnePrime hLogSumLe7 hLogQOnePrimeLeZ hRPrimeLower hRPrimeUpper gradedFamily3 hFamilySpec11 ζ hζ
  have hbij : ∀ d : (∀ _x : GridParameters Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : GridParameters Φ β r, ZMod q') => liftAdd a d := by
    intro d
    have hf : (fun a : (∀ _x : GridParameters Φ β r, ZMod q') => liftAdd a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSizeNonneg3
  have hWideCardBound : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := scaleData.env.hMLePow
  have hTNegTenEqInv : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hTPos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hCardMulTNegTenNonneg : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hTPos.le _)
  have hτ1 : (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hWideCardBound (Real.rpow_nonneg hTPos.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add hTPos _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hsum : (∑ _x : GridParameters Φ β r, (q₂ : ℝ) / qZero) ≤ Fintype.card (GridParameters Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hTNegTenEqInv, div_le_iff₀ hQZeroRealPos, inv_mul_eq_div, le_div_iff₀ (pow_pos hTPos 10)]
    exact hQOnePrimeLe
  have hs := WideScaleTransfer.card_coord_shift_nonassoc_le (σ := GridParameters Φ β r) (Q := fun _ => q') (q := fun _ => qZero) (p := fun _ => q₂)
  have hMod := asympMonotone_threePointCombination (q' := q') hN.h_pos hN.one_le_r R₀ (stackScaledComap (β := β) s.y) hLogProdLe
  have hτ : ((Finset.univ.filter fun p : (∀ _x : GridParameters Φ β r, ZMod q') × (∀ _x : GridParameters Φ β r, ZMod qZero) ×
        (∀ _x : GridParameters Φ β r, ZMod q₂) =>
        liftAdd (liftAdd p.1 p.2.2) p.2.1 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : GridParameters Φ β r, ZMod q') * Fintype.card (∀ _x : GridParameters Φ β r, ZMod qZero) *
          Fintype.card (∀ _x : GridParameters Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := TransferCertificate.le_compose_of_mostly_eq (combine3 := liftAdd) (τ := (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    hLApplied hUle hbij hCardMulTNegTenNonneg hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine TransferCertificate.le_mono_error2 hch ?_
  have hTLeH : sc.T ≤ h := le_trans (le_self_pow₀ hOneLeT (by omega)) scaleData.env.threshold_le_half
  have hOneLeFactor : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have : 1 ≤ shiftedLevelCount β r := by
      unfold shiftedLevelCount
      have := hN.one_le_r
      omega
    exact_mod_cast this
  have hTLeProduct : sc.T ≤ scaledHeight2 h * shiftedLevelCount β r := by
    have := mul_le_mul_of_nonneg_left hOneLeFactor (le_trans hTPos.le hTLeH)
    unfold scaledHeight2
    linarith
  have hParameterEstimate := WideScaleTransfer.two_div_add_error_le_low_digit_sum hT hM1 hWideCardBound hTLeProduct
  set m := Real.sqrt (Fintype.card (GridParameters Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := PrimePowerApproximation.lowDigitSum sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hTPos.le _
  have hEtaSqrtRThetaNonneg : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  have hSqrtMulONonneg : 0 ≤ Real.sqrt (segmentDegree β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) scaleData.oNonneg
  have hDeltaRNonneg : 0 ≤ deltaR := le_trans (by have := hRadiusLe7.hBase3; positivity) hRadiusLe7.lo_le2
  have hWeightedErrorNonneg : 0 ≤ ((segmentDegree β r : ℝ) + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg scaleData.eNonneg2 (mul_nonneg scaleData.lambdaNonneg (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg scaleData.deltaNonneg (by linarith)
  have hAMulMNonneg : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have hEtaSqrtMulMNonneg : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg hEtaSqrtRThetaNonneg (by linarith)
  have hSqrtOMulMNonneg : 0 ≤ Real.sqrt (segmentDegree β r + 1) * o * m := mul_nonneg hSqrtMulONonneg (by linarith)
  have hTermMulMNonneg : 0 ≤ deltaR * m := mul_nonneg hDeltaRNonneg (by linarith)
  have hWeightedErrorMulMNonneg : 0 ≤ ((segmentDegree β r : ℝ) + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg hWeightedErrorNonneg (by linarith)
  have hEightKLeMax : 8 * K ≤ max uniformThetaSelfBound (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have hALeAMulM : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW hAMulMNonneg, hX _ _ _ hKW hWeightedErrorMulMNonneg, hX _ _ _ hKL hAMulMNonneg, hX _ _ _ hKL hSqrtOMulMNonneg, hX _ _ _ hKL hTermMulMNonneg,
    hX _ _ _ hKL hWeightedErrorMulMNonneg, hX _ _ _ hKU hAMulMNonneg, hX _ _ _ hKU hEtaSqrtMulMNonneg, hX _ _ _ hEightKLeMax hAMulMNonneg, hX _ _ _ hEightKLeMax hEtaSqrtMulMNonneg, hX _ _ _ hEightKLeMax hSqrtOMulMNonneg,
    hX _ _ _ hEightKLeMax hTermMulMNonneg, hX _ _ _ hEightKLeMax hWeightedErrorMulMNonneg, hX _ _ _ hK1 hAMulMNonneg, hX _ _ _ hK1 hEtaSqrtMulMNonneg, hX _ _ _ hK1 hSqrtOMulMNonneg, hX _ _ _ hK1 hTermMulMNonneg,
    hX _ _ _ hK1 hWeightedErrorMulMNonneg]

end ZetaTheory.SieveParams
