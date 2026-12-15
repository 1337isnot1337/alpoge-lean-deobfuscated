/- Reading edition
Establishes explicit and uniform Gram upper bounds for iterated coordinates when the
second scaled cap interval precedes the first.
-/

module
public import P.Zeta.C.CapPairGramEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CapPairGramEstimates

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}


set_option maxHeartbeats 800000 in
theorem gram_upper_second_before_first_explicit (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') +
      1000 * Q.coords4 ^ (1000 : ℝ) * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hInvTPos : 0 < sc.T⁻¹ := inv_pos.mpr hTPos
  have hInvTLeOne : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ hTPos.ne']
  have hTNegEightLeInv : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := zpow_neg_le_inv hOneLeT (by norm_num)
  have hTNegEightNonneg : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg hTPos.le _
  have hZLower := Q.hOneLeScale6
  have hZPos : (0 : ℝ) < Q.coords4 := by linarith
  have hOneLeBeta : 1 ≤ g.β := one_le_beta3 Q.D
  have hBetaPos : (0 : ℝ) < g.β := by linarith
  have hZPowLeRpow : ∀ k : ℕ, k ≤ 1000 → Q.coords4 ^ k ≤ Q.coords4 ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hZLower (by exact_mod_cast hk)
  have hZRpowNonneg : (0 : ℝ) ≤ Q.coords4 ^ (1000 : ℝ) := Real.rpow_nonneg hZPos.le _
  have hZ2 : Q.coords4 ≤ Q.coords4 ^ 2 := by nlinarith
  have hZSqLeCube : Q.coords4 ^ 2 ≤ Q.coords4 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 hZPos.le]
  have hZCubeLeFourth : Q.coords4 ^ 3 ≤ Q.coords4 ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hZSqLeCube hZPos.le]
  obtain ⟨hy2, -, hu2⟩ := Q.norm_le_of_boundedBy
  have hNormAux := Q.norm_from_zero_filtration_eq.1
  have hy0 := normOf_nonneg (S.reduce2 (Q.xs Q.D.c₀))
  have hu0 := normOf_nonneg (S.reduce2 Q.u')
  have hF0 := normOf_nonneg (S.stepFiber Q.D.transfer16.X)
  have hNormYLeZ : norm2 (S.reduce2 (Q.xs Q.D.c₀)) ≤ Q.coords4 := le_of_sq_le_sq_of_nonneg2 hy0 hZPos.le (by linarith)
  have hNormULeZ : norm2 (S.reduce2 Q.u') ≤ Q.coords4 := le_of_sq_le_sq_of_nonneg2 hu0 hZPos.le (by linarith)
  have hNormFLeZ : norm2 (S.stepFiber Q.D.transfer16.X) ≤ Q.coords4 := le_of_sq_le_sq_of_nonneg2 hF0 hZPos.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.ul_base_zero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, hVSpec, hpr, hx⟩ := Q.zeroWitness Q.D.c₀
  have hXEstimate := Q.D.norm_sq_le_of_good_combined_point (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ hVSpec hpr _ hx
  have hUEstimate := Q.E.norm_sq_le_of_good_swapped_point Q.u' Q.offset12
  have hyT : (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.coords4 * sc.T⁻¹ :=
    mul_le_mul (by linarith) hTNegEightLeInv hTNegEightNonneg (by linarith)
  have hNormUTBound : (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.coords4 * sc.T⁻¹ :=
    mul_le_mul (by linarith) hTNegEightLeInv hTNegEightNonneg (by linarith)
  have hTwoZInvTLeTwoZ := mul_le_mul_of_nonneg_left hInvTLeOne (by linarith : (0 : ℝ) ≤ 2 * Q.coords4)
  have hFirstNormLe : norm2 Q.frobeniusIteratedFiltration ≤ 2 * Q.coords4 := by
    rw [(Q.iterated_coords_norm_and_gram_eq (S.reduce2 Q.u')).1]
    exact le_of_sq_le_sq_of_nonneg2 (normOf_nonneg _) (by linarith) (by nlinarith)
  have hSecondNormLe : norm2 Q.secondIteratedCoord ≤ 2 * Q.coords4 := by
    rw [(Q.iterated_coords_norm_and_gram_eq (S.reduce2 Q.u')).2.1]
    exact le_of_sq_le_sq_of_nonneg2 (normOf_nonneg _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.eps3 + sc.T⁻¹) with hδ | hδ
  · have hc1 := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber Q.frobeniusIteratedFiltration Q.secondIteratedCoord OnePoint.infty
    have hFiberInnerUpper := (abs_le.mp (abs_inner_le_norm_mul_norm (Q.frobeniusIteratedFiltration.eval2 OnePoint.infty) (Q.secondIteratedCoord.eval2 OnePoint.infty))).2
    rw [LocalModels.ProjectiveFiltration.normFromZero_genericFiber, LocalModels.ProjectiveFiltration.normFromZero_genericFiber] at hFiberInnerUpper
    have hc3 := mul_le_mul hFirstNormLe hSecondNormLe (normOf_nonneg _) (by linarith)
    have hYUInnerLower := (abs_le.mp (abs_inner_le_norm_mul_norm (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u'))).1
    have hNormProdLeZSq := mul_le_mul hNormYLeZ hNormULeZ hu0 hZPos.le
    have hOneLeEighthRoot : (1 : ℝ) ≤ (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have hScaledRpowLeMulRoot := mul_le_mul_of_nonneg_left hOneLeEighthRoot (mul_nonneg (by norm_num) hZRpowNonneg : (0 : ℝ) ≤ 1000 * Q.coords4 ^ (1000 : ℝ))
    have hZSqLeRpow := hZPowLeRpow 2 (by norm_num)
    linarith
  obtain ⟨δ, hDeltaDef⟩ : ∃ d : ℝ, d = Q.eps3 + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hDeltaDef] at hδ ⊢
  have hThetaZeroBound := Q.hThetaZeroNonneg
  have hDeltaPos : 0 < δ := by rw [hDeltaDef]; linarith
  have hThetaZeroLeDelta : Q.eps3 ≤ δ := by rw [hDeltaDef]; linarith
  have hInvTLeDelta : sc.T⁻¹ ≤ δ := by rw [hDeltaDef]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have hRSqEqDelta : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt hDeltaPos.le
  have hr1 : r ≤ 1 := by nlinarith only [hRSqEqDelta, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [hRSqEqDelta, hr1, hr0]
  have hRLeDeltaEighth : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hDeltaPos hδ.le (by norm_num)
  have hEtaPos : 0 < g.η := g.etaPos
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have hEMulOneAddEtaLeOne : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hOneLeEtaZ : 1 ≤ g.η * Q.coords4 := by
    have h := mul_le_mul_of_nonneg_left Q.hEtaInvLe hEtaPos.le
    rwa [mul_inv_cancel₀ hEtaPos.ne'] at h
  have hEtaLeTwiceOneSubE : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.scaleEta_pos_le_one] : (0 : ℝ) ≤ 1 - g.η)]
  have hOneLeTwoZMulOneSubE : 1 ≤ 2 * Q.coords4 * (1 - e) := by linarith [mul_le_mul_of_nonneg_left hEtaLeTwiceOneSubE hZPos.le]
  have hOneSubEPos : 0 < 1 - e := by nlinarith only [hOneLeTwoZMulOneSubE, hZPos]
  obtain ⟨pPowB, hxDef2⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hOneLePPowB : 1 ≤ pPowB := by rw [hxDef2]; exact one_le_pow₀ hP1
  have hPowUpper3 := Q.pow_le.2
  have hPPowBPrimeNonneg : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, hMDef⟩ : ∃ x : ℝ, x = pPowB * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMDef]; exact one_le_mul_of_one_le_of_one_le hOneLePPowB hOneLeBeta
  have hMNonneg : 0 ≤ M := by linarith
  have hBetaLeM : g.β ≤ M := by rw [hMDef]; exact le_mul_of_one_le_left hBetaPos.le hOneLePPowB
  have hUnitVal : gapCost Q = (1 - e) * M := by unfold gapCost; rw [← hed, ← hxDef2, hMDef]
  have hFirstCostEq : dampedFrobeniusLowerScale Q = e * (pPowB * Q.D.lo) := by unfold dampedFrobeniusLowerScale; rw [← hed, ← hxDef2]
  have hUnitPos : 0 < gapCost Q := by rw [hUnitVal]; exact mul_pos hOneSubEPos (by linarith)
  have hUnitLeM : gapCost Q ≤ M := by rw [hUnitVal]; exact mul_le_of_le_one_left hMNonneg (by linarith)
  have hMLeTwoZUnit : M ≤ 2 * Q.coords4 * gapCost Q := by rw [hUnitVal]; linarith [mul_le_mul_of_nonneg_right hOneLeTwoZMulOneSubE hMNonneg]
  have hLoLeBetaZ : Q.D.lo ≤ g.β * Q.coords4 := Q.D.lo_le.trans Q.upper_scale_le.1
  have hLoPos : 0 < Q.D.lo := by linarith [Q.D.lamLower]
  have hFirstCostNonneg : 0 ≤ dampedFrobeniusLowerScale Q := by rw [hFirstCostEq]; exact mul_nonneg he0.le (mul_nonneg (by linarith) hLoPos.le)
  have hFirstCostLe : dampedFrobeniusLowerScale Q ≤ M * Q.coords4 := by
    rw [hFirstCostEq]
    have a := mul_le_mul_of_nonneg_left hLoLeBetaZ (by linarith : (0 : ℝ) ≤ pPowB)
    have b : 0 ≤ pPowB * Q.D.lo := mul_nonneg (by linarith) hLoPos.le
    have c := mul_le_of_le_one_left b he1
    rw [hMDef]; linarith
  have hFirstCostLeCube : dampedFrobeniusLowerScale Q ≤ M * Q.coords4 ^ 3 :=
    hFirstCostLe.trans (mul_le_mul_of_nonneg_left (hZ2.trans hZSqLeCube) hMNonneg)
  have hTNegTwentyLeDelta : sc.T ^ (-20 : ℤ) ≤ δ := (zpow_neg_le_inv hOneLeT (by norm_num)).trans hInvTLeDelta
  have hTNegNineLeDelta : sc.T ^ (-9 : ℤ) ≤ δ := (zpow_neg_le_inv hOneLeT (by norm_num)).trans hInvTLeDelta
  have hTNegTwentyNonneg : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg hTPos.le _
  have hTNegNineNonneg : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg hTPos.le _
  have hDOLeBetaDelta : Q.D.o ≤ 20 * g.β * δ := by
    unfold SphereCapData.o; exact mul_le_mul_of_nonneg_left hTNegTwentyLeDelta (by linarith)
  have hEOLeBetaDelta : Q.E.o ≤ 20 * g.β * δ := by
    unfold SphereCapData.o; exact mul_le_mul_of_nonneg_left hTNegTwentyLeDelta (by linarith)
  have hDONonneg : 0 ≤ Q.D.o := by unfold SphereCapData.o; exact mul_nonneg (by linarith) hTNegTwentyNonneg
  have hEONonneg : 0 ≤ Q.E.o := by unfold SphereCapData.o; exact mul_nonneg (by linarith) hTNegTwentyNonneg
  have hDErrorLe : Q.D.hThirdOpposite ≤ 4 * δ := by
    unfold SphereCapData.hThirdOpposite; exact mul_le_mul_of_nonneg_left hTNegNineLeDelta (by norm_num)
  have hEErrorLe : Q.E.hThirdOpposite ≤ 4 * δ := by
    unfold SphereCapData.hThirdOpposite; exact mul_le_mul_of_nonneg_left hTNegNineLeDelta (by norm_num)
  have hDErrorNonneg : 0 ≤ Q.D.hThirdOpposite := by unfold SphereCapData.hThirdOpposite; exact mul_nonneg (by norm_num) hTNegNineNonneg
  have hYErrorLeTwoZDelta : normalizedErrorTerm Q ≤ 2 * Q.coords4 * δ := by
    unfold normalizedErrorTerm; exact hyT.trans (mul_le_mul_of_nonneg_left hInvTLeDelta (by linarith))
  have hCostDeltaBound : combinedOffset2 Q ≤ 23 * M * Q.coords4 * δ := by
    unfold combinedOffset2
    rw [← hxDef2]
    have hX : Q.D.o + Q.D.lo * Q.eps3 + g.β * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.coords4 * δ := by
      have a := mul_le_mul hLoLeBetaZ hThetaZeroLeDelta hThetaZeroBound (mul_nonneg hBetaPos.le hZPos.le)
      have b : g.β * ((norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.coords4 * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left hInvTLeDelta (by linarith))) hBetaPos.le
      have c := mul_le_mul_of_nonneg_left hZLower (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ pPowB)
    rw [hMDef]; linarith
  have hErrorLeMZSqDelta : totalOffset Q ≤ 27 * M * Q.coords4 ^ 2 * δ := by
    unfold totalOffset
    have a := mul_le_mul hFirstCostLe hNormFLeZ hF0 (mul_nonneg hMNonneg hZPos.le)
    have b := mul_le_mul a hDErrorLe hDErrorNonneg (mul_nonneg (mul_nonneg hMNonneg hZPos.le) hZPos.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have hErrorLeSixZR : secondErrorScale Q ≤ 6 * Q.coords4 * r := by
    unfold secondErrorScale
    have hActivityBound := Q.E.transfer16.betaLower
    have hActivityPos : 0 < Q.E.transfer16.betaScale2 := by linarith
    have hEHiNonneg : 0 ≤ Q.E.hi := by linarith [Q.E.lamLower, Q.E.lo_le]
    have hHiThetaSumNonneg : 0 ≤ Q.E.hi * Q.eps3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg hEHiNonneg hThetaZeroBound) (mul_nonneg (mul_nonneg hBetaPos.le (sq_nonneg _)) hTNegEightNonneg)
    have hHiThetaSumBound : Q.E.hi * Q.eps3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.coords4 ^ 2 * δ := by
      have a := mul_le_mul Q.upper_scale_le.2 hThetaZeroLeDelta hThetaZeroBound (mul_nonneg hBetaPos.le hZPos.le)
      have b := mul_le_mul_of_nonneg_left (sq_mul_zpow_neg_eight_le_inv hOneLeT) hBetaPos.le
      have hBetaInvTLeBetaDelta := mul_le_mul_of_nonneg_left hInvTLeDelta hBetaPos.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (hZLower.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have hThetaQuotientLe : 2 * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.transfer16.betaScale2 * (Q.E.hi * Q.eps3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold SphereCapData.inftyOrderBound
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) hHiThetaSumNonneg
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have hActivityMulSumBound : 2 * Q.E.transfer16.betaScale2 * (Q.E.hi * Q.eps3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.coords4 * r * Q.E.transfer16.betaScale2) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left hHiThetaSumBound (by linarith : (0 : ℝ) ≤ 2 * Q.E.transfer16.betaScale2)
      have b := mul_le_mul_of_nonneg_left hActivityBound (by positivity : (0 : ℝ) ≤ 4 * Q.E.transfer16.betaScale2 * Q.coords4 ^ 2 * δ)
      have e : (2 * Q.coords4 * r * Q.E.transfer16.betaScale2) ^ 2 = 4 * Q.E.transfer16.betaScale2 * Q.coords4 ^ 2 * δ * Q.E.transfer16.betaScale2 := by
        rw [← hRSqEqDelta]; ring
      linarith
    have hsq : √(2 * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k : ℝ)) ≤ 2 * Q.coords4 * r * Q.E.transfer16.betaScale2 :=
      (Real.sqrt_le_sqrt (hThetaQuotientLe.trans hActivityMulSumBound)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZPos.le) hr0) hActivityPos.le))
    have hSqrtDivActivityBound : √(2 * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k : ℝ)) / Q.E.transfer16.betaScale2 ≤ 2 * Q.coords4 * r := by
      rw [div_le_iff₀ hActivityPos]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right hZLower hr0
    linarith
  have hUnitErrorSqBound : gapCost Q ^ 2 * normalizedErrorTerm Q + 2 * gapCost Q * totalOffset Q ≤ (11 * Q.coords4 ^ 2 * r * gapCost Q) ^ 2 := by
    have hε0 := hUnitPos.le
    have a := mul_le_mul_of_nonneg_left hYErrorLeTwoZDelta (sq_nonneg (gapCost Q))
    have b := mul_le_mul_of_nonneg_left hErrorLeMZSqDelta (by linarith : 0 ≤ 2 * gapCost Q)
    have c := mul_le_mul_of_nonneg_left hMLeTwoZUnit (by positivity : (0 : ℝ) ≤ 2 * gapCost Q * 27 * Q.coords4 ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * gapCost Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans hZSqLeCube).trans hZCubeLeFourth) hq
    have d2 := mul_le_mul_of_nonneg_right hZCubeLeFourth hq
    have d3 : (0 : ℝ) ≤ Q.coords4 ^ 4 * (δ * gapCost Q ^ 2) := by positivity
    have e : (11 * Q.coords4 ^ 2 * r * gapCost Q) ^ 2 = 121 * (Q.coords4 ^ 4 * (δ * gapCost Q ^ 2)) := by rw [← hRSqEqDelta]; ring
    linarith
  have hSqrtUnitErrorBound : √(gapCost Q ^ 2 * normalizedErrorTerm Q + 2 * gapCost Q * totalOffset Q) ≤ 11 * Q.coords4 ^ 2 * r * gapCost Q :=
    (Real.sqrt_le_sqrt hUnitErrorSqBound).trans_eq (Real.sqrt_sq (by positivity))
  have hCostEstimate := gram_iterated_coord_bound Q hb
  have t1 : dampedFrobeniusLowerScale Q * Q.eps3 ≤ M * Q.coords4 ^ 3 * r :=
    mul_le_mul hFirstCostLeCube (hThetaZeroLeDelta.trans hδr) hThetaZeroBound (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.coords4 ^ 3 * r) := by
    have a := mul_le_mul hPowUpper3 hEOLeBetaDelta hEONonneg (by positivity)
    have b := mul_le_mul hBetaLeM hδr hDeltaPos.le hMNonneg
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.coords4 ^ 3)
    linarith
  have hA : dampedFrobeniusLowerScale Q * norm2 (S.stepFiber Q.D.transfer16.X) + gapCost Q * norm2 (S.reduce2 (Q.xs Q.D.c₀)) ≤ 2 * M * Q.coords4 ^ 2 := by
    have a := mul_le_mul hFirstCostLe hNormFLeZ hF0 (mul_nonneg hMNonneg hZPos.le)
    have b := mul_le_mul hUnitLeM hNormYLeZ hy0 hMNonneg
    have c := mul_le_mul_of_nonneg_left hZ2 hMNonneg
    linarith
  have hWeightedNormSumNonneg : 0 ≤ dampedFrobeniusLowerScale Q * norm2 (S.stepFiber Q.D.transfer16.X) + gapCost Q * norm2 (S.reduce2 (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg hFirstCostNonneg hF0) (mul_nonneg hUnitPos.le hy0)
  have hErrorMulNormSumBound := mul_le_mul hErrorLeSixZR hA hWeightedNormSumNonneg (by positivity : (0 : ℝ) ≤ 6 * Q.coords4 * r)
  have hSqrtProductBound := mul_le_mul hSecondNormLe hSqrtUnitErrorBound (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.coords4)
  have u1 := mul_le_mul_of_nonneg_right hMLeTwoZUnit (by positivity : (0 : ℝ) ≤ Q.coords4 ^ 3 * r)
  have hScaledUnitBound := mul_le_mul_of_nonneg_right hZCubeLeFourth (mul_nonneg hr0 hUnitPos.le)
  have key : gapCost Q * pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ gapCost Q * (pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + 88 * (Q.coords4 ^ 4 * r)) := by
    linarith only [hCostEstimate, t1, t2, hErrorMulNormSumBound, hSqrtProductBound, u1, hScaledUnitBound]
  have hfin := le_of_mul_le_mul_left key hUnitPos
  have f1 := mul_le_mul (hZPowLeRpow 4 (by norm_num)) hRLeDeltaEighth hr0 hZRpowNonneg
  have f2 : (0 : ℝ) ≤ Q.coords4 ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg hZRpowNonneg (Real.rpow_nonneg hDeltaPos.le _)
  linarith only [hfin, f1, f2]

end CapPairGramEstimates

theorem gram_upper_of_second_cap_before_first : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : PermutingSymmetry w.toExt)
    (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + K * Q.coords4 ^ K * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ bound12 indexType2 _ _ _ _ N _ AlgNumbers _ C _ _ cp p S Q hb
  exact CapPairGramEstimates.gram_upper_second_before_first_explicit Q hb

end ZetaTheory.SmallDigitFold
