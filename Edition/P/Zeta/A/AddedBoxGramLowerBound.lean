/- Reading edition
Gives a lower bound for the pairing of the generic fibre evaluation with a shifted
family on added boxes. The bound holds for a large enough scale parameter under narrow
profile support, a scale gap, and the stated size and radius bounds. Warning:
`threshold_le_half` states `sc.T ≤ sc.G` with no half. `shear6`, `ScaleConditions2` and
`GradedFamilies2` carry archive suffixes. `hRadiusLe5` and `hOneLeRadius` bound
`D'.degree2`, not a radius. `nondegenerate_comp_balanced` proves uniformity.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.R.ReweightedShearedBoxFamily

public import P.Zeta.G.GradedDataSwapApproximation
public import P.Zeta.S.StackedAndPartitionNormBounds
public import P.Zeta.L.LiftedResidueFibreGramBounds
public import P.Zeta.P.PrimeWeightTransferParameters
public import P.Zeta.P.PolynomialSizeEstimates
public import P.Analytic.M.MeasureTheoryPublicExports
public import P.Zeta.O.OppositeCellNormAndGramBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.isPadicScaling

set_option maxHeartbeats 800000 in
theorem added_box_family_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator : ℝ), 2 ≤ denominator → scaleGap e N 1 denominator → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
      D.z (Fin.last k) = LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂
        hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) →
      k * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator / denominator) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) := by
  obtain ⟨cP, hP⟩ := LiftedResidueFibreBounds.shifted_approximant_fibre_gram_lower hS (c₁ + 8)
  obtain ⟨cS, hSwap⟩ := GradedDataSwap.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := StackedAndPartitionNormBounds.normFromZero_sq_lifted_and_partition hS
  obtain ⟨cA, hA⟩ := WittInputsSetup.sheared_witt_inputs hS (c₁ + 8)
  refine ⟨cP + cS + cN + cA + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g hScaleConditions hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh denominator hTwoLeDenominator hScaleGap Θ hTheta
    hThetaSpec10 J k ν hν hKGeThree hKLeTPow hNuAbsLe σ' hσ1 hSigmaLeLo hFourHiLeKSigma hΛ R hR1 hRGeSigmaGPowFive hRLeGPowSeven B' Z hU s hSLeH hSNotNu D hDGCastSuccEq hREQ hDz hTransferAux2 hPartitionAux2
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with htDef2
  have htPos : 0 < t := by rw [htDef2]; exact inv_pos.mpr (pow_pos hTPos _)
  have hHundredLeTPow : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := hHundredLeT.trans (le_self_pow₀ hOneLeT (by omega))
  have htLeHundredth : t ≤ 1 / 100 := by
    rw [htDef2, one_div]; exact inv_anti₀ (by norm_num) hHundredLeTPow
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [htDef2, pow_add]; field_simp
  have hTOneHundredthLeT : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hkLeT2 : (k : ℝ) ≤ sc.T := hKLeTPow.trans hTOneHundredthLeT
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hKGeThree
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : 1 ≤ lo := hOneLeSigma.trans hSigmaLeLo
  have hOneLeHi : (1 : ℝ) ≤ hi := hOneLeLo.trans hlh
  have hSigmaNonneg : (0 : ℝ) ≤ σ' := by linarith
  have hSigmaAddHiLe : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right hThreeLeK hSigmaNonneg
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans hTOneHundredthLeT
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have hSevenLeY : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.primeGe P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.bounded2 P0 hP0).2
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hSevenLeY
  have hnNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hnLeT : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left hOneLeLogY hnNonneg
    linarith [sc.depthBound2]
  have hmLeT : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans hnLeT
  have hLogQLeT : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.hLogQLe6 α).trans (by linarith)
  obtain ⟨D', hg', hR', hFinite, hDProp, hApprox, hEndDist, hDistBound⟩ :=
    hSwap c (by omega) w sc g hScaleConditions hG e st m l L q₀ N Q H hC J ν hKLeTPow hNuAbsLe σ' hσ1 hi (hSigmaLeLo.trans hlh) hFourHiLeKSigma R hR1 hRGeSigmaGPowFive
      hRLeGPowSeven B' Z hU D hREQ hDz hPartitionAux2
  have hNT := hN c (by omega) w sc g hScaleConditions hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh hOneLeLo sc.T hmLeT hLogQLeT J
  have hNTheta := hN c (by omega) w sc g hScaleConditions hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh hOneLeLo Θ hTheta hThetaSpec10 J
  set Y := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)) with hYDef
  have hCardTermLe : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg hTPos.le hTPos.le
    linarith
  have hNormYLe : norm2 Y ≤ 4 * sc.T :=
    SizeEstimates2.le_of_sq_le_sq_of_nonneg6 (normOf_nonneg _) (by linarith) ((hNT s hSLeH B' Z hU).1.trans hCardTermLe)
  have hNormNuYLe : ∀ u : Fin k, norm2 ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ 4 * sc.T := fun u =>
    SizeEstimates2.le_of_sq_le_sq_of_nonneg6 (normOf_nonneg _) (by linarith) ((hNT (ν u) (hNuAbsLe u) B' Z hU).2.1.trans hCardTermLe)
  have hNormBoxLe : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ 4 * sc.T :=
    SizeEstimates2.le_of_sq_le_sq_of_nonneg6 (normOf_nonneg _) (by linarith) ((hNT s hSLeH B' Z hU).2.2.trans hCardTermLe)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with hEtaDef
  set zBound : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with hProdEq5
  have hSigmaAddHiNonneg : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have hEtaNonneg : 0 ≤ η := by rw [hEtaDef]; have := mul_nonneg hSigmaAddHiNonneg htPos.le; linarith
  have htLeOne : t ≤ 1 := htLeHundredth.trans (by norm_num)
  have hEtaLe : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left htLeOne hSigmaAddHiNonneg
    rw [hEtaDef]; linarith
  have hErrBound6 : zBound ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left hOneLeT hSigmaAddHiNonneg
    rw [hProdEq5]; linarith
  have hDistZLeEta : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ η := fun u =>
    (hApprox u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) htPos.le
      rw [hEtaDef]; linarith)
  have hFinalDist : dist (D'.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ η := hEndDist.trans (by
    have := mul_nonneg hSigmaNonneg htPos.le
    rw [hEtaDef]; linarith)
  have hNormZLe : ∀ u, norm2 (D'.z u) ≤ zBound := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := SizeEstimates2.norm_le_dist_add_norm2 (D'.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B'))
      have h2 : norm2 (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ hi * (4 * sc.T) := by
        rw [← MetricCone.smul_box, MetricCone.normOf_smul, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left hNormBoxLe (by linarith)
      have h3 := mul_nonneg hSigmaNonneg hTPos.le
      rw [hProdEq5]; linarith
    | cast u =>
      have h1 := SizeEstimates2.norm_le_dist_add_norm2 (D'.z u.castSucc) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))
      have h2 : norm2 (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [MetricCone.normOf_smul]; exact mul_le_mul_of_nonneg_left (hNormNuYLe u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) hTPos.le
      have h4 := hDistZLeEta u
      rw [hProdEq5]; linarith
  have hgCastSuccEq : ∀ u : Fin k, D'.g u.castSucc = shear6 (ν u) := fun u => by rw [hg']; exact hDGCastSuccEq u
  have hgLastEq : D'.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty := by rw [hg']; exact hTransferAux2
  have hPApp := hP c (by omega) w sc g hScaleConditions hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν hKGeThree hKLeTPow hNuAbsLe σ'
    hσ1 hSigmaLeLo hFourHiLeKSigma hΛ B' Z hU s hSLeH hSNotNu D' hgCastSuccEq hgLastEq η zBound hEtaNonneg hEtaLe hErrBound6 hNormZLe hDistZLeEta hFinalDist
  have hPairUniform : Uniform2 (fun o => liftAdd (B' o) (Z o)) := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced (pair2 B' Z) hU
  have hy : w.PathApproximation Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g hScaleConditions hG e st m l L q₀ N Q H hC J s hSLeH _ hPairUniform
  have hy0 : Y.mean2 = 0 := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).mean _ hPairUniform
  have hOneLeH : 1 ≤ H := hC.one_le_height_of_totalRadius_pos
  have hLogOneAddAbsLe : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.hLogHLe2
    have h4 := mul_le_mul_of_nonneg_right hHundredLeT hTPos.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have hLogNuLe : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    hLogOneAddAbsLe _ (hNuAbsLe v)
  have hLogSLe : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := hLogOneAddAbsLe _ hSLeH
  set S : ℝ := 2 * (D'.degree2 : ℝ) + sc.G ^ 4 + 2 with hSDef
  have hDegreeEq : (D'.degree2 : ℝ) = (k + 1) * R := by
    unfold LocalModels.Data2.degree2
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have hTwoLeR : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg hSigmaNonneg (pow_nonneg (by linarith) 5)
    linarith
  have hOneLeRadius : (1 : ℝ) ≤ D'.degree2 := by
    rw [hDegreeEq]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with hXDef
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hRadiusLe5 : (D'.degree2 : ℝ) ≤ 2 * X ^ 8 := by
    rw [hDegreeEq]; exact SizeEstimates2.mul_le_two_pow_eight hOneLeT hTLeG hOneLeSigma hkLeT2 (by linarith) hRLeGPowSeven
  have hSumDNonneg : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => DegreeTheory.D_nonneg w.d (hFinite v)
  have hSumDLe : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => hDProp v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact SizeEstimates2.signed_divisor_le_pow hOneLeT hTLeG hOneLeSigma hkLeT2 hkNonneg hSigmaAddHiLe (by linarith) h1
  have hAuxEst := PrimeWeightTransferBounds.transfer_cost_le_sq_mul_weight (degree2 := (D'.degree2 : ℝ)) (totalDegree3 := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    hHundredLeT hTLeG hOneLeSigma hOneLeRadius hRadiusLe5 hSumDNonneg hSumDLe hΛ (by omega) htDef2 hSDef
  have hSumEq : shiftComplexityBound w D' sc.T + (translationFibreHeightBound w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.degree2 : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.degree2 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.degree2))) +
        (∑ v, w.d.D (D'.z v) + (D'.degree2 : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.degree2 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.degree2)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold shiftComplexityBound translationFibreHeightBound; ring
  obtain ⟨K, hK0, hEpsBoundLtOne, hSqrtBoundLeT⟩ := PrimeWeightTransferBounds.exists_pos_div_add_lt_and_sqrt_le (ε := 2 * t)
    (A := shiftComplexityBound w D' sc.T + (translationFibreHeightBound w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.lambda_pos2 htPos.le (by rw [hSumEq]; exact hAuxEst)
  have hε : 2 * t + shiftComplexityBound w D' sc.T / (K * sc.ω.Λ) +
      (translationFibreHeightBound w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + shiftComplexityBound w D' sc.T / (K * sc.ω.Λ) +
        (translationFibreHeightBound w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (shiftComplexityBound w D' sc.T + (translationFibreHeightBound w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact hEpsBoundLtOne
  have hMainStep := GenericFiberGramLift.gram_genericFiber_lower_bound w sc.ω D' ν hgCastSuccEq hgLastEq hFinite hOneLeT hLogNuLe s hSNotNu hLogSLe hy hy0 htPos
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [hSDef]; linarith)
    (by have : (0 : ℝ) ≤ D'.degree2 := Nat.cast_nonneg _; rw [hSDef]; linarith) hK0 hPApp hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hFiberDistLe : dist (D.supportFiltration.eval2 ((s : ℚ), 1)) (D'.supportFiltration.eval2 ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (LocalModels.dist_supportFiltration_eval_le D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => hDistBound v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := abs_inner_sub_le_norm_mul_dist Y (D.supportFiltration.eval2 ((s : ℚ), 1)) (D'.supportFiltration.eval2 ((s : ℚ), 1))
  rw [inner_comm Y, inner_comm Y] at hip
  have hipLower := (abs_le.mp hip).1
  have hFiberNormLe : norm2 (D'.supportFiltration.eval2 ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * zBound := by
    refine (ZetaTheory.OppositeCellBounds.generic_fiber_norm_le_sum D' hp).trans ?_
    calc ∑ v, norm2 (D'.z v) ≤ ∑ _v : Fin (k + 1), zBound := Finset.sum_le_sum fun v _ => hNormZLe v
      _ = ((k : ℝ) + 1) * zBound := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hSqrtRadKLe : √(4 * (D'.degree2 : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [hSDef]; linarith) hK0.le :
      4 * (D'.degree2 : ℝ) * K ≤ 8 * S * K)).trans hSqrtBoundLeT
  set normY := norm2 Y with hNormYDef
  set normFiber := norm2 (D'.supportFiltration.eval2 ((s : ℚ), 1)) with hNormSectionDef
  set errTerm := 2 * (t + 4 * t) + √(8 * S * K) with hErrTermDef
  have hNormYNonneg : 0 ≤ normY := normOf_nonneg _
  have hNormFiberNonneg : 0 ≤ normFiber := normOf_nonneg _
  have hErrNonneg : 0 ≤ errTerm := by rw [hErrTermDef]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have hErrLe : errTerm ≤ 11 * t := by rw [hErrTermDef]; linarith
  have hkSuccLe : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have hkNonneg2 : (0 : ℝ) ≤ k := by linarith
  have hSigmaNonneg : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with hCast2
  have hWNonneg : 0 ≤ W := by
    rw [hCast2]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hSigmaNonneg) hTPos.le) htPos.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * normY ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * normY ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 hNormYLe hNormYNonneg (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg hkNonneg2 hSigmaNonneg) htPos.le)))
      _ = 40 * W := by rw [hCast2]; ring
  have hErrBoundK : zBound ≤ 10 * (k * σ') * sc.T := hErrBound6.trans (by gcongr)
  have hEtaLeKSigma : η ≤ 5 * (k * σ') := hEtaLe.trans (by gcongr)
  have htTermLe : t * (((k : ℝ) + 1) * (zBound + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : zBound + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul hSigmaAddHiLe (by linarith) htPos.le (by positivity)
      have hkSigmaNonneg : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left hOneLeT hkSigmaNonneg
      linarith
    have a2 : ((k : ℝ) + 1) * (zBound + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul hkSuccLe a1 (by
        have h1 := mul_nonneg hSigmaAddHiNonneg htPos.le; have h2 := mul_nonneg hSigmaAddHiNonneg hTPos.le
        rw [hProdEq5]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (zBound + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 htPos.le
      _ = 32 * W := by rw [hCast2]; ring
  have hOneLeKSqSigma : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) hOneLeSigma
  have htNormYLe : t * normY ≤ 4 * W := by
    calc t * normY ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left hNormYLe htPos.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right hOneLeKSqSigma (mul_nonneg hTPos.le htPos.le)
          rw [hCast2]; linarith
  have hCrossTermLe : (normFiber + normY) * errTerm ≤ 264 * W := by
    have a1 : normFiber + normY ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have hNormFiberBound : normFiber ≤ (2 * k) * (10 * (k * σ') * sc.T) := hFiberNormLe.trans (mul_le_mul hkSuccLe hErrBoundK (by
        have h2 := mul_nonneg hSigmaAddHiNonneg hTPos.le; rw [hProdEq5]; linarith) (by linarith))
      have hNormYBound : normY ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := hNormYLe.trans (by
        have := mul_le_mul_of_nonneg_right hOneLeKSqSigma hTPos.le
        linarith)
      linarith
    calc (normFiber + normY) * errTerm ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 hErrLe hErrNonneg (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hSigmaNonneg) hTPos.le; linarith)
      _ = 264 * W := by rw [hCast2]; ring
  have hErrSqHalfLe : errTerm ^ 2 / 2 ≤ 61 * W := by
    have a1 : errTerm ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ hErrNonneg hErrLe 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left htLeOne htPos.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [hCast2]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le hOneLeKSqSigma hOneLeT
      have := mul_le_mul_of_nonneg_right h1 htPos.le
      linarith
    linarith
  have hSqrtTermLe : √(4 * (D'.degree2 : ℝ) * K) * normY ≤ 4 * W := by
    calc √(4 * (D'.degree2 : ℝ) * K) * normY ≤ t * normY := mul_le_mul_of_nonneg_right hSqrtRadKLe hNormYNonneg
      _ ≤ 4 * W := htNormYLe
  have hTotalWLe : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, hCast2]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have hConstLeTPow : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hHundredLeT 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left hConstLeTPow (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left hkLeT2 hkNonneg2
      have hSigmaTTNonneg : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg hSigmaNonneg hTPos.le) htPos.le
      have := mul_le_mul_of_nonneg_right h1 hSigmaTTNonneg
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have hKSigmaTNonneg : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg hkNonneg2 hSigmaNonneg) htPos.le
      have := mul_le_mul_of_nonneg_right a1 hKSigmaTNonneg
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have hCountBound5 : 14 * ((k : ℝ) + 1) * normY + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator / denominator) + k)) / 2 := by
    have hCardSumEq : 2 * Fintype.card Pl + Fintype.card Rest = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have hOneLeThetaOfPos : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have hTLeQ : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.alphaProductBound α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
        have h4 := mul_le_mul h2 h3 hTPos.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (hHundredLeT.trans hTLeQ)
      exact h1.trans (hThetaSpec10 α)
    exact SizeEstimates2.error_le_main_term hKGeThree (by omega) (by omega) (by linarith) hNormYNonneg hTheta (Nat.cast_nonneg _) hOneLeThetaOfPos
      (hNTheta s hSLeH B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * normY =
      4 * (((k : ℝ) + 1) * normY) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * normY := by rw [hEtaDef]; ring
  have e2 : normY * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * normY) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * normY := by ring
  have hLinearCombEq : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * normY + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * normY =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * normY := by ring
  have hMulAssocEq : 14 * ((k : ℝ) + 1) * normY = 14 * (((k : ℝ) + 1) * normY) := by ring
  have hdn := mul_le_mul_of_nonneg_left hFiberDistLe hNormYNonneg
  linarith [hMainStep, hipLower, hdn, e1, e2, hLinearCombEq, hMulAssocEq, hs1, htTermLe, hCrossTermLe, hErrSqHalfLe, hSqrtTermLe, hTotalWLe, hCountBound5]

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
