/- Reading edition
Combines the listed structural, analytic and transport hypotheses to derive a conjunction
of the principal model, closure, bound and existence statements used later in the
development.
-/

import P.MixedShimura.T.ThetaTransportAndModelSpecAssembly
import P.MixedShimura.M.MonomialCompositionAndThetaModelAssembly

set_option autoImplicit false
namespace MixedShimura2.C

theorem glue2 (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b1 : hBOne) (good : unipotentGrowth) (blockSumEmbedding : isBoundedMeasurable2) (powAct : TransportPreservesDimension) (gc : GaloisTransportExists) :
    IsTaylorDominated ∧ BoundedDiagonalTorsion ∧ uniformThetaSelfBound ∧ DefiningMatrixHeightBound ∧ ThetaModelExistence ∧ AnalyticCurveStatement ∧ MonomialCoordinateCompatibility ∧ ThetaModelSpecStatement ∧ BoundedModelPairsExist :=
  have hCoverage := taylor_domination_of_inputs G l k b1 blockSumEmbedding powAct gc
  have hComp := coordinate_result_of_analytic_hypotheses G l k b1 blockSumEmbedding hCoverage
  have cl := closed_iff_common_zero_locus G l k b1 blockSumEmbedding hCoverage hComp
  have hFinal := approx_parallelogram_limit_of_inputs G l k b1 blockSumEmbedding hComp
  ⟨hCoverage, hComp, cl, defining_matrix_height_bound2 G l blockSumEmbedding cl, theta_model_existence_of_inputs G l b1 good blockSumEmbedding cl, exists_monomial_coordinate_data l b1 blockSumEmbedding, hFinal,
    theta_model_spec_of_inputs G l b1 good blockSumEmbedding powAct gc hComp cl hFinal, bounded_model_pairs_of_inputs G l b1 good blockSumEmbedding gc cl⟩

end MixedShimura2.C
