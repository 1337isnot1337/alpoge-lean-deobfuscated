/- Reading edition
Combines theta ratio derivatives, transcendence, generation, jet comparison and
divisibility inputs into a transcendence conclusion, and combines normalization inputs
into a height bound together with nonnegativity of finite log norms.
-/

module
public import P.AbelianHeights.F.FiniteLogNormInputStatements
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra
public import P.AbelianHeights.T.ThetaModelBaseChange
public import P.AbelianHeights.D.DifferentialModelBaseChange
public import P.AbelianHeights.L.LocalLogNormBaseChangeScaling

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_transcendence_assembly (hD : thetaRatioPolynomialDerivatives) (hT : thetaRatioTranscendenceBound)
    (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators) (hK : localDivisibilityFromJetComparison)
    (hO : thetaConclusionFromLocalDivisibility) (hAn : ThetaSeriesAnalyticity) (sumExpansion : aeRelationsAlgebraic)
    (baseInput10 : thetaRatioJacobianNonzero) : locallyAnalyticQuotient := by
  refine hO hAn sumExpansion fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := baseInput10 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (hIndexJ hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem height_and_nonneg_of_inputs (hBase9 : heightBoundFromInputs)
    (hLogNormNonneg5 : logNormNonnegFromInputs) (hL : localHeightNormalizationBound)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      AlgebraicElementsAreRational g M hM) :
    finLogNormNeBotStatement ∧ finLogNormEventuallyNonnegative :=
  ⟨hBase9 hL baseChange_thetaModel differential_model_base_change finLogNorm_base_change_scale hAlg,
    hLogNormNonneg5 hL baseChange_thetaModel differential_model_base_change finLogNorm_base_change_scale hAlg⟩

end ArithmeticCore.AbelianHeights2
