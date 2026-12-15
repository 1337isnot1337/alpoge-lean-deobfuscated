/- Reading edition
Combines the individual reduction implications into a single chain object and derives the
main existence statement from the foundational hypotheses supplied to it.
-/

import P.Varieties.O.OperatorModelReductionAssembly
import P.Varieties.A.AnalyticityOfPolynomialFamilies
import P.Varieties.R.RationalChartFormTransformation
import P.Varieties.L.LineFieldExistence
import P.Varieties.D.DataExistenceFromOperatorWords
import P.Varieties.S.SmoothLocalTopFormFromAnalyticity
import P.Varieties.N.NearbyLineFieldNondegeneracy
import P.Varieties.L.LocalTrivializationExists
import P.Varieties.M.MatrixDerivativeRepresentation
import P.Varieties.N.NormSquaredIntegralIdentity
import P.Varieties.C.ConeParametrizationFromAnalyticity
import P.Varieties.B.BlockJacobianDeterminantFactorization
import P.Varieties.C.CurveLiftsAnalyticFamilies
import P.Varieties.P.PushedWitnessConstruction
import P.Varieties.T.TangentProjectionCompatibility
import P.Varieties.N.NumberFieldLatticeMatrixWords
import P.Varieties.D.DataSecondOrderProperties
import P.Varieties.V.ValidDataConstancyAndDiscriminant
import P.Varieties.V.ValidDataFromAnalyticInputs
import P.Varieties.V.ValidDataMassBound
import P.Varieties.U.UniformContractionExponents

namespace ProjectiveVarieties2

theorem OperatorModel.reduction_chain_holds : OperatorModel.ReductionChain where
  AnalyticityHypothesis := OperatorModel.analyticity_hypothesis_holds
  chartTransform2 := OperatorModel.chart_form_transformation_assembly
  lineField := OperatorModel.line_field_existence_proof
  ThetaMatrices := OperatorModel.data_existence_of_inputs
  operatorData := OperatorModel.smooth_local_top_form_of_analyticity
  TraceNonvanishingFamily := OperatorModel.line_fields_nondegenerate_nearby_proof
  localTrivialization3 := OperatorModel.local_trivialization_exists_proof
  derivativeRepr := OperatorModel.matrix_derivative_rep_of_trivialization
  normSquaredIntegral := OperatorModel.norm_sq_eq_integral_of_inputs
  chartVolume := OperatorModel.cone_cover_of_analyticity
  lineFieldFactorization := OperatorModel.block_jacobian_assembly
  auxInput11 := OperatorModel.family_statement_of_components
  PushedWitnessConstruction := OperatorModel.pushed_witness_exists_of_inputs
  TangentProjectionCompatibility := OperatorModel.tangent_projection_assembly
  holomorphicProps := OperatorModel.data_vanishing_correction_analytic
  secondOrderProps := OperatorModel.data_second_order_properties
  constProps := OperatorModel.valid_data_const_and_discriminant
  nuProps := OperatorModel.valid_data_of_analytic_inputs
  approxValid := OperatorModel.valid_data_mass_bound
  contractBounds := OperatorModel.uniform_contraction_exponents_exist

theorem hWitness : ExistsIteratedDerivativeModel := OperatorModel.reduction_chain_holds.hWitness OperatorModel.projective_geometry_inputs_hold OperatorModel.lattice_theta_bounded

end ProjectiveVarieties2
