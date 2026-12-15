/- Reading edition
Gives two assemblies of a level-wise theta embedding statement from cutting, isogeny,
nonvanishing, gradient independence and level hypotheses, one using a degree bound and one
using a height sum input.
-/

module
public import P.AbelianHeights.T.ThetaEmbeddingBoundAssemblyPart2
public import P.AbelianHeights.T.TorsionPreservingThetaMapsAreSymplecticPart2
public import P.AbelianHeights.T.ThetaBidegreeFourierDimensionBound
public import P.AbelianHeights.R.ReducedThetaFoundationsAssemblyPart2
public import P.AbelianHeights.T.ThetaPolynomialFourierRigidity
public import P.AbelianHeights.G.GaloisUntwistedThetaPointImagePart2
public import P.AbelianHeights.E.EvenLevelThetaClassNonvanishingPart2
public import P.AbelianHeights.T.ThetaLevelIsogenyAssemblyPart2
public import P.AbelianHeights.T.ThetaAgreementFromBoundAssemblyPart2
public import P.AbelianHeights.T.ThetaImageAlgebraicDependence
public import P.AbelianHeights.T.ThetaEquivarianceDeterminesSymplecticMatrixPart2
public import P.AbelianHeights.L.LevelTwoAffineThetaPeriodsPart2
public import P.AbelianHeights.T.ThetaPolynomialFourierDimensionBound
public import P.AbelianHeights.L.LevelTwoThetaSamplingImageInclusionPart2
public import P.AbelianHeights.U.UniformScaledThetaJacobianDescentPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_embedding_assembly (hBaseInput14 : LevelTwoThetaImageCharacterized)
    (hBD : bigradedThetaDimensionBound) (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    (hCutInput : EvenLevelThetaTorsionSampling) (hExistsM2 : ThetaIdealBaseChangeEventually)
    (hLevelInput : EventuallyRationalWronskianRelation) : NormalizedRefAfterQuarticExtExists :=
  theta_embedding_bound_of_inputs even_level_theta_class_nonvanishing level_two_affine_theta_periods
    torsion_preserving_map_symplectic level_two_sampling_image_inclusion
    theta_level_isogeny_assembly agreement_of_component_bounds scaled_jacobian_uniform_descent
    reduced_theta_foundations_assembly theta_congruence_determines_linear_map
    galois_stable_theta_image theta_dependence_of_rank_bound hBD theta_polynomial_finrank_bound hBaseInput14
    hBoundInput hNAux8 auxInput7 hJump2 hCutInput hExistsM2 hLevelInput

theorem theta_embedding_assembly_via_height (hBaseInput14 : LevelTwoThetaImageCharacterized)
    (hUniformTheta : WeightedDimensionBound) (hCD : weightedDimensionBound)
    (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    (hCutInput : EvenLevelThetaTorsionSampling) (hExistsM2 : ThetaIdealBaseChangeEventually)
    (hLevelInput : EventuallyRationalWronskianRelation) : NormalizedRefAfterQuarticExtExists :=
  theta_embedding_assembly hBaseInput14
    (dimension_bound_from_fourier hUniformTheta fourier_coeffs_determine_theta_poly hCD) hBoundInput hNAux8 auxInput7 hJump2
    hCutInput hExistsM2 hLevelInput

end ArithmeticCore.AbelianHeights2
