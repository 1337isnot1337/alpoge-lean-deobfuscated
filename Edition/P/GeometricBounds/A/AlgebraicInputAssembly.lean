/- Reading edition
Combines the integral derivation model, extension and covering conditions, and pointwise
estimates into the required collection of algebraic hypotheses.
-/

import P.GeometricBounds.L.LogFormReductionAssembly
import P.Hyperbolicity.S.SmoothModelsAndLocalMonomialGenerators
import P.Hyperbolicity.L.LocallyPrincipalIdealSheafTools
import P.Hyperbolicity.M.ModelTransferAlongSchemeTowersPart2
import P.Hyperbolicity.P.ProjectiveModelChartRealization
import P.Hyperbolicity.M.ModelChartIdealGeneration
import P.Hyperbolicity.V.ValuativeDominationAndTranscendenceBasesPart2
import P.Hyperbolicity.P.PrimitiveElementsAndPeriodRepresentations
import P.Hyperbolicity.Q.QuantitativeLocalFiberChartsPart2
import P.Hyperbolicity.V.ValuativeDominationEvaluationBoundPart2
import P.Hyperbolicity.F.FiberInterpolationAndPolynomialExtensionPart2
import P.Hyperbolicity.H.HolomorphicPointwiseAndCompactnessBounds
import P.Hyperbolicity.C.ComplexPointApproximationOffZeroLoci
import P.Hyperbolicity.I.InterpolationContradictionDuplicate

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2

theorem cone_reduction_inputs : ConeReductionInputs where
  smoothModelMonomial := Log2.smooth_model_monomial_step Log2.resolution_exists Log2.principalization extension_companion
    (Log2.exists_model_at_tower_top compatible_chart_ideals_homogeneous_gen)
  regularity5 := exists_dominating_ratio_basis
  cover := exists_common_period_representation
  exists_local_sheets_of_covering := common_pointwise_input
  bounded := eval_bound_of_valuative_domination common_pointwise_input
  card_weightLevel_sqrt_growth := polynomial_extension_by_interpolation holomorphic_pointwise_input common_pointwise_input
  bound32 := interpolation_contradiction_step complex_point_approximation

end ArithmeticCore.MilnorWood2.ArithmeticModel
