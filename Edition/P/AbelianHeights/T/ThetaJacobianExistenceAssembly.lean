/- Reading edition
Assembles many theta, ideal, and descent hypotheses into the main structural statements,
including normalized reference forms for suitable levels and existence of cyclotomic theta
Jacobians.
-/

module
public import P.AbelianHeights.M.MainResultAssembly
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_ideal_assembly (hComplete : ideal_over_subfield_assembly) (hFinal11 : ideal_galois_stable_assembly)
    (hExpand7 : poly_expansion_of_monomial) (hUniform7 : exp_unique_of_fourier_unique)
    (hBase21 : galois_poly_of_monomial) (hcomp : ∀ g M : ℕ, ideal_mem_iff_parts_vanish g M)
    (hfin : ∀ g M : ℕ, exponent_fibers_finite g M) (hSecondStep6 : ∀ g M : ℕ, monomial_hasSum_expansion g M)
    (hUniform16 : fourier_coeffs_unique) (hScaleEq24 : ∀ g M : ℕ, coeff_cyclotomic_and_integral g M)
    (hBase58 : kernel_span_over_subfield) (hmt : ∀ (g M : ℕ) (hM : 0 < M), galois_twist_monomialCoeff g M hM)
    (hbt : ∀ g M : ℕ, bihomogeneous_twist_comm g M) :
    (∀ g M : ℕ, ThetaIdealCyclotomicSpan g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), ThetaIdealTwistInvariance g M hM := by
  have hE : ∀ g M : ℕ, poly_hasSum_expansion g M := fun g M => hExpand7 g M (hfin g M) (hSecondStep6 g M)
  have hU := hUniform7 hUniform16
  refine ⟨fun g M => hComplete g M (hcomp g M) (hfin g M) (hE g M) (hU g) (hScaleEq24 g M) hBase58,
    fun g M hM => hFinal11 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (hScaleEq24 g M)
      (hBase21 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem exists_normalized_ref_assembly (hFirst16 : scaledRefFormFromRelation)
    (h₁ : wedgeQuotientFormula) (h₂ : wedgeMultilinearExpansion) (h₃ : topFormsAreMultiples)
    (h₄ : wedgeBaseChange) (h₅ : thetaEvalInjective) (h₆ : thetaEvalCompatible)
    (h₇ : wronskianEvalFormula) (hχ : completeSystemMonomialNonzero)
    (hU : integralWronskianRelationsExist) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ ScaledIntegralRefForm g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, hFirst16 h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem cyclotomic_jacobian_existence (hFirst16 : cyclotomicThetaJacobianReduction)
    (hFinite21 : thetaJacobianExistenceFromDescent)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → rationalWronskianRelation g M)
    (h₁ : scaledThetaJacobianWellDefined) (h₂ : descendedThetaJacobianContinuity)
    (h₃ : thetaJacobianLocalPresentations) (h₄ : continuousIntegralRootIsRational) (h₅ : clearIntegralRootDenominator)
    (h₆ : thetaVanishingIdealPrime) (h₇ : positiveLevelThetaNonvanishing) (h₈ : ThetaSeriesAnalyticity)
    (h₉ : presentationNonzeroLocusDense) (h₁₀ : completeSystemMonomialNonzero)
    (hdesc : ∀ g M : ℕ, thetaJacobianCoefficientDescent g M) : cyclotomicThetaJacobianExistence :=
  hFirst16 (hFinite21 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end ArithmeticCore.AbelianHeights2
