/- Reading edition
Assembles form normalization, fiber trace formulas, residue duality, pole growth estimates
and representation independence into the auxiliary parameter estimates.
-/

import P.GeometricBounds.O.OrthonormalBasisAndAntisymDetIdentity
import P.GeometricBounds.L.LocalGrowthThroughPowerCoordinates
import P.GeometricBounds.S.SliceExtensionByCoordinateScaling
import P.GeometricBounds.F.FiberProductAntisymRegularity
import P.GeometricBounds.R.ResidueDualityFromFiberTraces
import P.GeometricBounds.C.CuspChartLiftAndWeightAssembly
import P.GeometricBounds.F.FiberTraceAndDifferentialBasis
import P.GeometricBounds.L.LaurentDifferentialCriterion
import P.GeometricBounds.L.LaurentChainRuleAndNormalizedForms
import P.GeometricBounds.D.DifferentialGramMatrixTransformation
import P.GeometricBounds.G.GramDeterminantBoundByAnnularTraces
import P.GeometricBounds.P.PoleOrderAndEvaluationGrowth
import P.GeometricBounds.D.DifferentialRepresentationInvariance
import P.GeometricBounds.G.GapMatricesAndNormalizedCoordinateBounds
import P.GeometricBounds.C.CuspL2OrderBounds
import P.GeometricBounds.F.FiberPowerCoverAndIntegration
import P.GeometricBounds.T.TwoDimensionalCoverExtension
import P.GeometricBounds.C.CoefficientEffectivityFromCuspGrowth
import P.GeometricBounds.C.CurveRigidityFromBoundedness
import P.GeometricBounds.R.RegularSubalgebraAndFamilyLift
import P.GeometricBounds.T.TensorBasesOnFiniteCoverPowers
import P.GeometricBounds.F.FiberTracePolynomialResidues

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

theorem differential_metric_steps : DifferentialMetricSteps where
  formNormalization2 := form_normalization_of_arithmetic
  dualInput2 := fiber_trace_of_arithmetic
  weightCount := residue_duality_of_fiber_trace
  card_weightLevel_sqrt_growth := pole_growth_from_arithmetic
  weightGrowth := laurent_differential_criterion
  auxBound15 := differential_rep_independence
  jointEstimate := gram_change_of_norm_invariance
  dualEstimates := gram_lower_bound_of_duality
  heightInput6 := normalized_coordinate_bounds
  transition4 := local_growth_of_gram_and_coordinates
  localData10 := slice_extension_of_independent
  levelData := fiber_power_integration_of_box
  tensor := tensor_basis_of_box_estimates
  tensorEstimate := gram_det_pow_antisym_identity
  localEstimate := fibered_antisym_det_regularity
  positive := weighted_section_exponent_bound
  levelData6 := weight_zero_basis_gram_exists
  fiberData2 := two_dim_cover_discriminant_extension
  towerInput4 := curve_family_extension_assembly
  lowerBound9 := cusp_growth_bound_assembly
  excessLower := coeff_effectivity_of_cusp_growth
  excessUpper := curve_rigidity_of_nonpositive_weight

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
