/- Reading edition
Combines stage hypotheses and small error estimates to establish valuation domination for
the transformed stack up to U − log Hn − 20 log T.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.S.ShearValuationDomination
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.F.FilteredShiftedRadiusMonotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.StageProfileEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

private theorem approximation_error_le_small_order {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {M t : ℝ} (hMNonneg2 : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    PrimePowerApproximation.lowDigitSum sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPos4
  have hOneLeT5 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have hSPos : 0 < s := Real.rpow_pos_of_pos hTPos _
  have hTEqSPow : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLowDigitSumEqInvPow : PrimePowerApproximation.lowDigitSum sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le, ← Real.rpow_neg hTPos.le, PrimePowerApproximation.lowDigitSum]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, PrimePowerApproximation.lowDigitSum, Real.rpow_neg hTPos.le]
  have hTenLeS : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt hSPos.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [hTEqSPow]; exact h1.trans_le h2
    exact absurd hTPos4 (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hSPos
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) hTenLeS
  have hSMulUEqOne : s * u = 1 := mul_inv_cancel₀ hSPos.ne'
  have hInvTEqUPow : sc.T⁻¹ = u ^ 243 := by rw [hTEqSPow, hu, inv_pow]
  have hMLeT3 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, hInvTEqUPow]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [hSMulUEqOne, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← hInvTEqUPow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hTPos ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have hUPowSplit : u ^ 243 = u * u ^ 242 := by ring
  have hUMulPowEightyLe : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have hUMulPowTwoFortyOneLe : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have hUMulPowTwoFortyTwoLe : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [hLowDigitSumEqInvPow, ho]
  nlinarith

theorem stage_stack_dominates_valuation (hS : ZeroEstimates.BandApproximantExists) : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AdmissibleWeight a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, CellStableFamily w sc (q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))
        (e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (ζ α).toStructuralData)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, hCZero⟩ := dominates_valuation_transformed_shear
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE hTPowLeT hMLeTheta hSup
    hSupBound6 hR1 hSqrtLe12 hq hParameterAux2 hlo hLogQGap hFloor hOrderAux2 hBalance6 hUT ζ hζ
  have hSmallerExponent : ScaleBounds7 c₀ Θ sc h η (Fintype.card σ) := ScaleBounds7.mono (Nat.le_succ c₀) hE
  have hScaleBounds : PrimePowerApproximation.isAdmissible2 sc := hE.prime_power_scale_of_bounds
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleBounds.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPos4
  have hOneLeT5 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTPos4
  clear hTPos4
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hTPowCZeroLeSmallT : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ hOneLeT5 (Nat.le_succ c₀)).trans hTPowLeT
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ hOneLeT5 (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans hTPowLeT
  have hSmallTPos : (0 : ℝ) < t := lt_of_lt_of_le hTPos htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.hMLePow
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have hMLeT3 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have hTenLeG : 10 ≤ sc.G := le_trans hTenLeT hG
    have hTenCubeLeGCube : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hTenLeG 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have hGNonneg : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) hTenLeG
      have hGMulCardLeGSq : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hMLeT3 hGNonneg
      have hTenSqLeGSq : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul hTenLeG hTenLeG (by norm_num) hGNonneg
      have hSqrtCardLeG : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨hGNonneg, by nlinarith⟩
      have hLogTLeG : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos hTPos
        linarith
      have hSqrtCardLogTBound : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hSqrtCardLeG hLogTLeG hLogTNonneg hGNonneg) (by norm_num)
      have hGSqMulTenCubeLe : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left hTenCubeLeGCube (mul_nonneg hGNonneg hGNonneg)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [hGMulCardLeGSq, hTenSqLeGSq, hSqrtCardLogTBound, hGSqMulTenCubeLe, this]
    refine h5.trans ?_
    rw [le_div_iff₀ hSmallTPos]
    nlinarith
  have hForAllV : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) (StructuralData.stack fun α => (ζ α).toStructuralData)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (filtered_shifted_shear_stack e ζ hζ (ν v) hScaleBounds hM) hrange
  have hApproximation : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaledIndicatorWeights A f)) (StructuralData.stack fun α => (ζ α).toStructuralData) lo U (PrimePowerApproximation.lowDigitSum sc 1) := by
    intro Q _ hQq hQBounds gradedFamily
    have key : ∀ α, Le (PrimePowerApproximation.addLiftedResidue (Q α) (q α)) (gradedFamily α).toRationalApproximantFamily.toStructuralData (ζ α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hTPos
      have hQNeZero : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero hQNeZero (pow_ne_zero _ hc0.ne')⟩
      have hOneLeCeilT : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have hCeilTLeTwoT : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one hTPos.le
        linarith
      have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero hQNeZero
      have hLogQMulCeilPow : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul hQPos.ne' (by positivity), Real.log_pow]
        norm_num
      have hLogCeilTNonneg : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg hOneLeCeilT
      have hLogCeilTLe : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) hTPos.ne']
        exact Real.log_le_log (by linarith) hCeilTLeTwoT
      have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have hLogQAlpha := hQBounds α
      have hLogQMulCeilPowUpper : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [hLogQMulCeilPow]; nlinarith
      have hLogQMulCeilPowLower : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [hLogQMulCeilPow]; nlinarith
      have supWitness := ((hSup (scaledIndicatorWeights A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) hLogQMulCeilPowLower hLogQMulCeilPowUpper).some
      have hQMulTPowLe : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le (Nat.le_ceil _) 10) hQPos.le
      exact PrimePowerApproximation.le_regular_of_le (fun _ _ => le_rfl) (gradedFamily α) (gradedFamily α) hQMulTPowLe (hLogQMulCeilPowUpper.trans hUT) supWitness (hζ α) (hQq α)
        (by linarith [hLogQAlpha.2]) hScaleBounds
    have hpi := ZetaTheory.TransferCertificate.le_stack key
    have hsq : Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 1 ^ 2) = PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 1 from Real.rpow_nonneg hTPos.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have hLowEstimate := hCZero (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := PrimePowerApproximation.lowDigitSum sc 1) hH hSmallerExponent hTPowCZeroLeSmallT hMLeTheta hSup hSupBound6 hz
    hParameterAux2 hlo hUT hLogQGap (StructuralData.stack fun α => (ζ α).toStructuralData) hForAllV hApproximation
  refine dominance_mono_upper_error le_rfl ?_ hLowEstimate
  have := approximation_error_le_small_order hScaleBounds (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.StageProfileEstimates
