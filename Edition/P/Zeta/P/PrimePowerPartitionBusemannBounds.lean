/- Reading edition
Compares Busemann values at scaled partition centers and gives a lower bound of −βZ⁻ᵏ for
the center constructed using a prime power divisor.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.S.ShiftedCompanionApproximation
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.P.PairExtensionGatherAndReduction
public import P.Zeta.G.GatheredPointGramLowerBounds
public import P.Zeta.A.AuxiliaryReductionBounds
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem prime_power_partition_busemann_bounds (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : GaloisWeightFamily L) (k₁ : κ), E.SizeParams m a q →
      E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (t.toNNReal • E.reducedPairPartition matrixBlock (E.P ^ r) X blockPoints)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (t.toNNReal • E.reducedPairPartition matrixBlock (E.P ^ r) X blockPoints)) := by
  intro integerShift k
  obtain ⟨k', c₁, hFirstBound⟩ := busemann_nu_box_add_ge (L := L) (integerShift + 5) (k + 1)
  obtain ⟨c₂, hSecondBound⟩ := norm_gather_sq_le (L := L)
  refine ⟨max (max c₁ c₂) (integerShift + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r t hTNonneg htA hr hRankLe a k₁ hMemAll
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hReducedCondition : E.withinBounds (integerShift + k + 10) := hE.mono (le_max_right _ _)
  have hcR : integerShift + k + 10 ≤ E.depth6 := hReducedCondition.1
  have hZT : E.Z ^ (integerShift + k + 10) ≤ E.sc.T := hReducedCondition.2.1
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : 1 ≤ E.Z := by linarith
  have hOneLeT : 1 ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hTPos : 0 < E.sc.T := by linarith
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have he0 : 0 < E.sc.e := E.sc.tPowInvPos
  have hTauPos : 0 < E.sc.τ := E.sc.tauPos
  have hc1 : 1 ≤ E.depth6 := by omega
  have hZPowLeT2 : ∀ j, j ≤ integerShift + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ hOneLeZ hj).trans hZT
  have hZLeT : E.Z ≤ E.sc.T := by simpa using hZPowLeT2 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hZPos.le hZLeT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have hELeInvZPow : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ hOneLeT)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have hRhoNonneg : 0 ≤ ρ := by positivity
  have hZPowEqRho : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have hZMulInvPowLeRho : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← hZPowEqRho]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hSixRhoLeSigma : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]; linarith
    have := inv_nonneg.2 (pow_nonneg hZPos.le k)
    nlinarith
  have hFamilyNondegenerate : Uniform2 (fun o k => X k o) := nondegenerate_fst_of_pair hF.2.2.1
  have hXNondegenerate : Uniform2 (X k₁) := (nondegenerate_family_iff.1 hFamilyNondegenerate).1 k₁
  set y := E.ℛ.evalOrZero a q (X k₁) with hyDef2
  have hy0 : y.mean2 = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, hMemAll.1, hMemAll.2.1, hMemAll.2.2.2.1, hMemAll.2.2.2.1,
      hMemAll.2.2.2.2, hXNondegenerate, rfl⟩).1.1
  have hNormYLeZ : norm2 y ≤ E.Z := by
    have h := hSecondBound E hBoundsSecond m q a (X k₁) hMemAll hXNondegenerate
    have := MetricCone.normOf_nonneg y
    nlinarith
  have hMembershipConsequence := ZetaTheory.ZeroDensityData2.PairExtension.shift_chain_of_integer_lifts E hMemAll
  obtain ⟨hU, hpr, hG, hCompanionLocal, hLogThree, hInitialLabelSpec⟩ :=
    ZetaTheory.ShiftedCompanionApprox.initialNodeLabel E matrixBlock m q q' X blockPoints integerShift hF r hr hRankLe k₁
  set companion := ZetaTheory.ShiftedCompanionApprox.shiftedCompanionSum E matrixBlock r X blockPoints k₁ with hPartitionDef2
  set V := ZetaTheory.ShiftedCompanionApprox.outerResidues E matrixBlock r X blockPoints k₁ with hVDef
  obtain ⟨partitionFamily, hUV, hIndependence⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hPartitionDecomp, hPartitionPairSpec⟩ := partitionElement_pair_of_indep (W := E.w.W) hIndependence
  have hUAux8 := (ZetaTheory.ImportedHeightTransferSite.reduced_pair_eq_boxAdd_and_gram_zero E.S hU).2
  set G := E.reducedPairPartition matrixBlock (E.P ^ r) X blockPoints with hGEq2
  have hGDecomp : G = partitionValue E.w.W companion ⊞₂ partitionValue E.w.W V := hG.symm.trans hPartitionDecomp
  have hFirstMomentLeftZero : (partitionValue E.w.W companion).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted partitionFamily.1)).1
  have hFirstMomentRightZero : (partitionValue E.w.W V).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted hUV.1)).1
  have hGFirstMomentZero : G.mean2 = 0 := by rw [← hG]; exact (E.w.W.degree_norm_embed (partitionPath_isAdapted hU.1)).1
  have hPartitionFirstMomentZero : (partitionValue E.w.W (E.upper_companion r (X k₁))).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted hCompanionLocal)).1
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have hLogCardProdNonneg : 0 ≤ Real.log (Fintype.card ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (integerShift + 4) := pow_le_pow_right₀ hOneLeZ (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (integerShift + 4) ≤ E.Z ^ (integerShift + 6) := by
      rw [show integerShift + 6 = (integerShift + 4) + 2 by omega, pow_add E.Z (integerShift + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos hZPos (integerShift + 4)).le
      linarith
    linarith [hZPowLeT2 (integerShift + 6) (by omega)]
  have hTLeTSq : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have hEntropyVLeTSq : H V ≤ E.sc.T ^ 2 := by rw [Uniform2.H hUV]; linarith
  have hHp : H (pair2 companion V) ≤ E.sc.T ^ 2 := by
    rw [Uniform2.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have hLogCardCopySumLe : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have hGramLower : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 y (partitionValue E.w.W V) :=
    ZetaTheory.RealizationSystem.GatheredGramLowerBounds.gram_partition_lower_bound E.ℛ hc1 hMembershipConsequence hMemAll.2.2.2.2 hXNondegenerate hUV.1 hEntropyVLeTSq
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 y G := by
    rw [← hG]; exact ZetaTheory.RealizationSystem.GatheredGramLowerBounds.gram_partition_lower_bound E.ℛ hc1 hMembershipConsequence hMemAll.2.2.2.2 hXNondegenerate hU.1 hHp
  set tNNReal : ℝ≥0 := t.toNNReal with htReal2
  have hTCoerce : (tNNReal : ℝ) = t := Real.coe_toNNReal t hTNonneg
  have hACastEqBetaZ : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold ZeroDensityData2.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have hTLeBetaZ : t ≤ E.g.β * E.Z := by rw [← hACastEqBetaZ]; exact htA
  have hSmulFirstMomentZero2 : (tNNReal • G).mean2 = 0 := by rw [Filtration2.degree_smul, hGFirstMomentZero, mul_zero]
  have hGramLeB : pairing2 y.center2 (tNNReal • G).center2 ≤ E.S.b y (E.S.nu2 (tNNReal • G)) :=
    (AuxiliaryTheory.IndexSet.inner_le_busemann E.S.stageFactor y (tNNReal • G)).1
  rw [ZeroEstimates.centered_of_first_moment_zero hy0, ZeroEstimates.centered_of_first_moment_zero hSmulFirstMomentZero2, MetricCone.inner_smul_right2, hTCoerce] at hGramLeB
  have hNegBetaRhoLeTGram : -(E.g.β * ρ) ≤ t * pairing2 y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * pairing2 y G := by
      have := mul_le_mul_of_nonneg_left hPG hTNonneg
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul hTLeBetaZ hε (by positivity) (by positivity)
    have hExpEqPow2 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZMulInvPowLeRho hBetaPos.le
    linarith
  have hBetaRhoLeBetaSigma : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) hBetaPos.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (partitionValue E.w.W (E.upper_companion r (X k₁))) (partitionValue E.w.W companion) ≤ 4 * E.sc.e :=
    (ZetaTheory.RealizationSystem.AuxiliaryReductionBounds.dist_partition_le_of_close E.w E.sc hCompanionLocal partitionFamily.1 hpr (by nlinarith) hLogCardCopySumLe).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 hOneLeT))
  have hm1 : (tNNReal • partitionValue E.w.W (E.upper_companion r (X k₁))).mean2 = 0 := by rw [Filtration2.degree_smul, hPartitionFirstMomentZero, mul_zero]
  have hSmulFirstMomentZero : (tNNReal • partitionValue E.w.W companion).mean2 = 0 := by rw [Filtration2.degree_smul, hFirstMomentLeftZero, mul_zero]
  have hbF := ZeroEstimates.abs_pairing_image_sub_le E.S.stageFactor hy0 hy0 hm1 hSmulFirstMomentZero
  rw [dist_self, zero_mul, add_zero, MetricCone.dist_smul_smul, hTCoerce] at hbF
  have hNormMulDistLe : norm2 y * (t * dist (partitionValue E.w.W (E.upper_companion r (X k₁))) (partitionValue E.w.W companion)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul hNormYLeZ (mul_le_mul hTLeBetaZ hdist dist_nonneg (by positivity)) (by positivity) hZPos.le
  have hZBetaErrorLe : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← hZPowEqRho, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hBetaPos.le
    exact mul_le_mul_of_nonneg_left hELeInvZPow (by positivity)
  have hAPos : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, hACastEqBetaZ]; positivity
  set t' : ℝ≥0 := tNNReal / E.A with htPrimeDef3
  have hATPrimeEq : E.A * t' = tNNReal := mul_div_cancel₀ tNNReal hAPos.ne'
  have hScaledTLeOne : t' ≤ 1 := by
    rw [htPrimeDef3, div_le_one hAPos, htReal2]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have hSmulScaledT : ∀ x : E.w.W.M.F, E.A • (t' • x) = tNNReal • x := fun x => by rw [smul_smul, hATPrimeEq]
  have hAMulScaledTEqT : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, hATPrimeEq, hTCoerce]
  have hu0 : (t' • partitionValue E.w.W companion).mean2 = 0 := by rw [Filtration2.degree_smul, hFirstMomentLeftZero, mul_zero]
  have hw0 : (t' • partitionValue E.w.W V).mean2 = 0 := by rw [Filtration2.degree_smul, hFirstMomentRightZero, mul_zero]
  have hZLeZPow : E.Z ≤ E.Z ^ (integerShift + 5) := le_self_pow₀ hOneLeZ (by omega)
  have hCompanionNormLeZPow : norm2 (partitionValue E.w.W companion) ≤ E.Z ^ (integerShift + 5) := by
    have h := norm_partition_sq_eq_log_card E companion partitionFamily
    have h2 : norm2 (partitionValue E.w.W companion) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [hLogThree]
    have h3 := (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hPartitionVNormLeZPow : norm2 (partitionValue E.w.W V) ≤ E.Z ^ (integerShift + 5) := by
    have h := norm_partition_sq_eq_log_card E V hUV
    have a1 : 2 * E.Z ^ (integerShift + 4) ≤ (E.Z ^ (integerShift + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (integerShift + 4) ≤ E.Z * E.Z ^ (integerShift + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (integerShift + 5) := by ring
        _ ≤ E.Z ^ ((integerShift + 5) * 2) := pow_le_pow_right₀ hOneLeZ (by omega)
    have h2 : norm2 (partitionValue E.w.W V) ^ 2 ≤ (E.Z ^ (integerShift + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 h2
  have hSmulCompanionNormLeZPow : norm2 (t' • partitionValue E.w.W companion) ≤ E.Z ^ (integerShift + 5) := by
    rw [MetricCone.normOf_smul]
    exact (mul_le_of_le_one_left (MetricCone.normOf_nonneg _) hScaledTLeOne).trans hCompanionNormLeZPow
  have hwn : norm2 (t' • partitionValue E.w.W V) ≤ E.Z ^ (integerShift + 5) := by
    rw [MetricCone.normOf_smul]
    exact (mul_le_of_le_one_left (MetricCone.normOf_nonneg _) hScaledTLeOne).trans hPartitionVNormLeZPow
  have hGramDiffBound : pairing2 (E.S.reduce2 (t' • partitionValue E.w.W companion)) (E.S.reduce2 (t' • partitionValue E.w.W V)) -
      pairing2 (t' • partitionValue E.w.W companion) (t' • partitionValue E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.reduce2 (t' • partitionValue E.w.W companion) = t' • E.S.stepFiber companion := ZeroEstimates.Field.ReductionData6.reduce_smul _ _ _
    have e2 : E.S.reduce2 (t' • partitionValue E.w.W V) = t' • E.S.stepFiber V := ZeroEstimates.Field.ReductionData6.reduce_smul _ _ _
    rw [e1, e2, MetricCone.inner_smul_smul, MetricCone.inner_smul_smul, hUAux8, hPartitionPairSpec]
    simp only [mul_zero, sub_self]
    positivity
  have hR := hFirstBound E hBoundsFirst y (t' • partitionValue E.w.W companion) (t' • partitionValue E.w.W V) hy0 hu0 hw0 (hNormYLeZ.trans hZLeZPow) hSmulCompanionNormLeZPow hwn hGramDiffBound
  rw [← MetricCone.smul_box, hSmulScaledT, hSmulScaledT, ← hGDecomp, MetricCone.inner_smul_right2, ← mul_assoc, hAMulScaledTEqT] at hR
  have hScaledGramLower : -(E.g.β * ρ) ≤ t * pairing2 y (partitionValue E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * pairing2 y (partitionValue E.w.W V) := by
      have := mul_le_mul_of_nonneg_left hGramLower hTNonneg
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul hTLeBetaZ hε (by positivity) (by positivity)
    have hExpEqPow2 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZMulInvPowLeRho hBetaPos.le
    linarith
  have hSixBetaRhoLeBetaSigma : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left hSixRhoLeSigma hBetaPos.le
    linarith
  have hSubLe := (abs_sub_le_iff.1 hbF).1
  linarith

end ZetaTheory.ZeroDensityData2

end
