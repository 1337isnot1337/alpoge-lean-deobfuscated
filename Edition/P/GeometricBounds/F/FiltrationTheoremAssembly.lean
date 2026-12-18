/- Reading edition
Collects the individual proofs of the filtration implications and applies their dependency
structure to obtain the combined theorem.
-/

import P.GeometricBounds.B.BasisReductionFromScaledAutomorphisms
import P.GeometricBounds.S.ScaledIntegralModelsAndRamification
import P.GeometricBounds.S.StandardFiltrationCoefficientBounds
import P.GeometricBounds.L.LaurentAutomorphismFromUniformizer
import P.GeometricBounds.S.ScaledLaurentAutomorphisms
import P.GeometricBounds.I.IntegralClosureCriteriaFromSeries
import P.GeometricBounds.M.MonomialLiftsByLowerGeneratorAdjustment
import P.GeometricBounds.S.SmoothDiskFromScaledLaurentBounds
import P.GeometricBounds.D.DiscriminantFromLaurentPointCriteria
import P.GeometricBounds.W.WeightedBoundsByLocalModelDescent
import P.GeometricBounds.F.FieldFiltrationsAndPoleGapCounts
import P.GeometricBounds.D.DVRCompletionAndRamifiedEmbeddings
import P.GeometricBounds.L.LaurentCoefficientGeneration
import P.GeometricBounds.C.CompleteLocalNormalizationLifting
import P.GeometricBounds.F.FieldBasisChangesAndLaurentExtensions
import P.GeometricBounds.F.FinitePointLociFromDualNumberRigidity
import P.GeometricBounds.I.ImportedModelFromResidueSeries
import P.GeometricBounds.G.GapMinorBasisChangeCriterion
import P.GeometricBounds.F.FirstOrderFiltrationNormalization
import P.GeometricBounds.F.FiltrationNormalFormByBasisChanges
import P.GeometricBounds.P.PolePowerConditionAndIntegralClosure
import P.GeometricBounds.P.PointedCurveModelsAtFinitePlaces
import P.GeometricBounds.S.SubringDescentForMonicPolePairs
import P.GeometricBounds.C.CoprimePolePairCoefficientBounds
import P.GeometricBounds.C.CoprimeMonicPoleRelations
import P.GeometricBounds.P.PolynomialCriterionForBasisChanges
import P.GeometricBounds.S.SquareZeroBasisChangeRigidity
import P.GeometricBounds.M.MonicPoleRootsFromScaledAutomorphisms
import P.GeometricBounds.P.PolynomialRelationsAndFiniteRank
import P.GeometricBounds.F.FiniteFamiliesOfNormalizedFiltrations
import P.GeometricBounds.N.NormalizedBasisChangeProperties

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

theorem filtration_reduction_steps : FiltrationReductionSteps where
  hBaseInput8 := unique_auto_from_uniformizer
  base2 := scaled_autos_of_uniformizer
  root := root_from_scaled_autos
  hReduce := basis_reduction_from_scaled_autos
  move := gap_change_criterion
  hMinimalVectors := field_structure_from_basis_reduction
  relation := pair_relations_of_field_structure
  pair := pair_coeff_subring_descent
  hPairInput4 := pair_relation_coeff_bounds
  generate := support_of_low_coeffs_in_subring
  hRelationData := standard_bounds_from_pair_bounds
  hSeriesAux2 := normalized_basis_change_properties
  hSeriesEstimates := basis_change_polynomial_criterion
  normalization3 := first_order_normalization_lift
  pullback_unique := square_zero_basis_change_rigidity
  normalForm := normal_form_from_basis_changes
  hNormalFormData := field_basis_change_and_extension
  normal_form_step := complete_local_normalization_lift
  base_locus := base_locus_finite_step
  hExtensionData := finite_normalized_family_after_ext
  extensions := dvr_completion_and_ramification
  model := reduction_gap_bound
  exists_dominated_localRing := weighted_tuple_bound
  exists_dualising_not_nodal := monomial_lift_from_series
  hWeightRelation2 := main_bounds_of_weighted_integrality
  hBoxAux4 := power_condition_properties
  reduction_step4 := pair_algebra_of_series_properties
  hModelInput5 := integral_closure_criteria_from_series
  hModelEstimates := discriminant_from_point_criteria
  hModelReduction := pointed_curve_filtration_models
  hCellInput2 := smooth_disk_of_scaled_coeff_bounds

theorem gradedFamily : CellDecomposition := filtration_reduction_steps.top

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
