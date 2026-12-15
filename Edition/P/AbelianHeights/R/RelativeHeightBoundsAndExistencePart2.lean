/- Reading edition
Assembles theta height bounds, a conductor and discriminant estimate, and regular model
existence and height independence, and establishes examples in every dimension.
-/

import P.AbelianHeights.F.FaltingsHeightBoundAssemblyPart3
import P.AbelianHeights.A.AbelianHeightsAssemblyPart2
import P.AbelianHeights.F.FinitePlaceNormsAndHeightIndependencePart2
import P.Periods.A.AbelianVarietyWithPeriodMatrix

namespace ArithmeticCore.AbelianHeights2

theorem theta_height_and_existence_of_inputs (hD : thetaRatioPolynomialDerivatives)
    (hT : thetaRatioTranscendenceBound) (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators)
    (hK : localDivisibilityFromJetComparison) (hO : thetaConclusionFromLocalDivisibility)
    (hBase9 : heightBoundFromInputs) (hLogNormNonneg5 : logNormNonnegFromInputs) :
    formHeightDiscriminantBound ∧ regularModelFiniteHeight :=
  ⟨relHeight_le_discr_bound, regular_model_height_of_theta_steps hD hT hG hIndexJ hK hO hBase9 hLogNormNonneg5⟩

theorem alt_theta_bound_and_exists_of_inputs (hD : thetaRatioPolynomialDerivatives)
    (hT : thetaRatioTranscendenceBound) (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators)
    (hK : localDivisibilityFromJetComparison) (hO : thetaConclusionFromLocalDivisibility)
    (hBase9 : heightBoundFromInputs) (hLogNormNonneg5 : logNormNonnegFromInputs) :
    ThetaRealizationHeightBound ∧ regularModelFiniteHeight :=
  ⟨relHeight_le_discr_bound_alt, regular_model_height_of_theta_steps hD hT hG hIndexJ hK hO hBase9 hLogNormNonneg5⟩

theorem relative_height_results_of_inputs (hD : thetaRatioPolynomialDerivatives)
    (hT : thetaRatioTranscendenceBound) (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators)
    (hK : localDivisibilityFromJetComparison) (hO : thetaConclusionFromLocalDivisibility)
    (hBase9 : heightBoundFromInputs) (hLogNormNonneg5 : logNormNonnegFromInputs)
    (hS : finLogNormSmulOfFormIn) : relHeightConductorBound ∧ existsRegularModelFiniteHeight ∧ regularModelHeightIndependent :=
  ⟨relHeight_conductor_bound, exists_regular_model_of_theta_steps hD hT hG hIndexJ hK hO hBase9 hLogNormNonneg5 hS,
    height_independent_of_theta_steps hD hT hG hIndexJ hK hO hBase9 hLogNormNonneg5 hS⟩


theorem theta_height_bound_and_existence : formHeightDiscriminantBound ∧ regularModelFiniteHeight :=
  ⟨relHeight_le_discr_bound, exists_regular_theta_model_finite_height⟩

theorem alt_theta_bound_and_existence : ThetaRealizationHeightBound ∧ regularModelFiniteHeight :=
  ⟨relHeight_le_discr_bound_alt, exists_regular_theta_model_finite_height⟩

theorem relative_height_bound_exists_and_eq :
    relHeightConductorBound ∧ existsRegularModelFiniteHeight ∧ regularModelHeightIndependent :=
  ⟨relHeight_conductor_bound, exists_regular_model_finite_height, regular_model_height_independent⟩


open Module NumberField IsDedekindDomain in
theorem exists_abelian_variety_of_dim (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety2 K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.hasSiegelPeriodMatrix ∧ ∀ w ∉ S, A.HasGoodReductionAt2 w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, hOmegaPos, hT, hS⟩ := PeriodLatticeRealization.exists_abelian_variety_with_period g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, hOmegaPos, hT⟩, hS⟩

end ArithmeticCore.AbelianHeights2
