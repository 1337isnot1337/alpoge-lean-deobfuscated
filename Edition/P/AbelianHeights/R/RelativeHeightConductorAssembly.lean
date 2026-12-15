/- Reading edition
Combines discriminant, base change, theta and chart hypotheses through intermediate
assembly lemmas to prove a relative height bound in terms of the conductor, plus a small
EReal division lemma.
-/

module

public import P.AbelianHeights.S.SectionsSeparatingTangentDirections
public import P.AbelianHeights.F.FunctionFieldMeromorphyReductions
public import P.AbelianHeights.E.EntireFunctionGcdReduction
public import P.AbelianHeights.L.LevelThetaNullIndependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module

lemma le_of_nat_mul_le {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem discr_bound_unramified_of_normalized (h : discrBoundOfNormalized)
    (hT : rootDiscriminantBound) : discrBoundUnramified :=
  h hT

theorem finLogNormSum_baseChange (hA : finLogNormBaseChange) (hB : localSumBaseChange) :
    finLogNormSumBaseChange := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.finLogNorm2 w) (fun w' => m'.finLogNorm2 w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem relHeight_baseChange_of_parts (h : relHeightBaseChangeOfParts) (h₁ : baseChangeModel)
    (h₂ : sumEmbeddingsBaseChange) (h₃ : finLogNormSumBaseChange) : relHeightBaseChange :=
  h h₁ h₂ h₃

theorem relHeight_conductor_bound_of_parts (hθ : formHeightDiscriminantBound) (h₁ : levelStructureFieldBound)
    (h₂ : thetaModelOfPeriodMatrix) (h₃ : relHeightBaseChange)
    (h₄ : discrBoundUnramified) (h₅ : integralElementsConstant)
    (h₆ : ThetaIdealDefinedOverField) : relHeightConductorBound := by
  intro g ε hε d
  obtain ⟨M₀, hMZeroPos, hIntApprox⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, hDegreeBound2⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨discrConst, hDiscrBound⟩ := h₄ D d
  choose errorTerm6 hUniformBound7 using fun d' => hIntApprox (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |discrConst| + ∑ d' ∈ Finset.range (D * d + 1), |errorTerm6 d'|, ?_⟩
  intro K _ A hd hg hTorsionWitness S hS m hm
  obtain ⟨σ, Ω, hOmegaPos, hTorsion⟩ := hTorsionWitness
  subst hg
  obtain ⟨L, _, _, _, j, i, y, hFieldCondition, hEmbeddingCondition, hi, hy, hζ, hTorsionLift, hunr⟩ := hDegreeBound2 K A σ Ω S hd rfl hOmegaPos hTorsion hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω hOmegaPos hTorsion L j i y hi hy hTorsionLift
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField2 (thetaFunctionField hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, hTorsionData⟩ := id hTorsion
  have hTorsionEstimate := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N hOmegaPos hTorsionData L j i y hi hy hTorsionLift
  have hL := hUniformBound7 (finrank ℚ L) Ω hOmegaPos L i y rfl hy hζ hTorsionEstimate F ρ hρ m' hm'
  have hdisc := hDiscrBound K L hd hEmbeddingCondition S hunr
  have hFinrankLe : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d hEmbeddingCondition
  have hAbsLeSum : |errorTerm6 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |errorTerm6 d'| :=
    Finset.single_le_sum (f := fun d' => |errorTerm6 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hFinrankLe))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |errorTerm6 d'|
  set n : ℝ := (finrank K L : ℝ) with hnDef
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have hMulLeMulAbs : B * discrConst ≤ B * |discrConst| := mul_le_mul_of_nonneg_left (le_abs_self discrConst) hB
  have hErrorLeT : errorTerm6 (finrank ℚ L) ≤ T := (le_abs_self _).trans hAbsLeSum
  have hOffsetNonneg : 0 ≤ B * |discrConst| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans hAbsLeSum)
  have hDiscrErrorBound : B * Real.log |(discr L : ℝ)| + errorTerm6 (finrank ℚ L) ≤ n * (B * X + (B * |discrConst| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + discrConst) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.relFaltingsHeight2 ≤ ((n * (B * X + (B * |discrConst| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 hDiscrErrorBound))
  exact le_of_nat_mul_le (by linarith) key

theorem chart_properties_of_parts (hD : uniformizationHitsOpens)
    (hE : hitsOpensImpliesLocalRepr) (hU : localRepresentationUnique)
    (hIndexJ : independentCoeffsForceZeroFunctions) : UniformizationAnalyticFacts := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, hIndexJ F A σ U t u N M hM hu hN⟩

theorem generic_input_of_parts (hD : uniformizationHitsOpens) (hL : thetaDifferentiableLine)
    (hPInput : entireQuotientGcd) (pStep : gcdToPeriodicFactorization)
    (hPCompat : normalizeAutomorphyFactor) (hqa : automorphyNormalizationImplication)
    (hqb : normalizeAutomorphyFactor2) (hLP : periodicEntireConstant) (hOneLeL4 : thetaFunctionsSpannedByBasis)
    (logBase : LevelThetaQuasiPeriodicity) (hLogInput : QuasiPeriodicSpannedByLevelTheta)
    (hKInput3 : thetaProductFormula) (hKC : thetaTranslateIndependence)
    (kReduce : thetaIndependenceReduction)
    (hKStep : thetaProductImplication) (hLogAux13 : ThetaProductFromBasics)
    (hqc : thetaSpaceReduction) (hq : thetaPolynomialRepresentationAssembly)
    (hDAux15 : localMeromorphicReduction) (hQInput3 : globalQuotientOfLocalQuotients)
    (hQStep3 : meromorphicPullbackReduction) (hr : hitsOpensAndSectionsGiveQuotient)
    (hc : reductionToThetaRatios) : FunctionsAreThetaRatios :=
  have hPQ := hq (hqa (pStep hPInput) hPCompat) hqb (hqc hLP hOneLeL4 (hLogAux13 logBase hLogInput (hKStep hKInput3 (kReduce hKC))))
  have hReductionResult := hr hD (hQStep3 hD (hDAux15 hD) hQInput3)
  hc hL hPQ hReductionResult

theorem relHeight_conductor_bound_full (hθ : formHeightDiscriminantBound) (h₁ : levelStructureFieldBound)
    (hb : ThetaRatioFunctionExpansion) (hgen : FunctionsAreThetaRatios) (hD : uniformizationHitsOpens)
    (hT : rootDiscriminantBound)
    (hL : thetaDifferentiableLine) (hP : thetaIdealPrime) (hN : baseCoordNotInIdeal)
    (hH : thetaIdealHomogeneous)
    (hE : hitsOpensImpliesLocalRepr) (hU' : hitsOpensImpliesReprUnique)
    (hCD : complexAffineSectionsDomain) (hFinite34 : functionFieldTrdegBound) (hCDStep : complexAffineTrdegReduction)
    (hDerivInput : holomorphicHasStrictFDeriv) (hInvInput : sectionsSeparateTangents)
    (invDeriv : invertibleDerivativeOfInputs) (hAVStep : affineChartCriteriaReduction)
    (hChartLift : sectionIndependenceImplication) (hIndexJ : coeffVanishImpliesFunctionVanish)
    (hd : ThetaModelAssembly)
    (hm : baseChangeModel) (he : sumEmbeddingsBaseChange) (hA : finLogNormBaseChange)
    (hB : localSumBaseChange) (hO : relHeightBaseChangeOfParts) (hU : discrBoundOfNormalized)
    (h₅ : integralElementsConstant) (hFinalInput4 : ThetaIdealDefinitionAssembly) : relHeightConductorBound :=
  have hCombinedResult := hAVStep hCD (hCDStep hCD hFinite34) (invDeriv hDerivInput hInvInput)
  have hTransferResult := chart_properties_of_parts hD hE (hU' hD) (hIndexJ (hChartLift hCombinedResult))
  relHeight_conductor_bound_of_parts hθ h₁ (hd hL hP hN hTransferResult hb hgen h₅)
    (relHeight_baseChange_of_parts hO hm he (finLogNormSum_baseChange hA hB))
    (discr_bound_unramified_of_normalized hU hT) h₅ (hFinalInput4 hL hH hTransferResult hb h₅)

end ArithmeticCore.AbelianHeights2
