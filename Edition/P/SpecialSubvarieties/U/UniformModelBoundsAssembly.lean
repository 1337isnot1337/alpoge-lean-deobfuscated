/- Reading edition
Combines canonical heights, local expansions, Bezout data and step indices to derive
uniform bounds for models and the padded refinement statement from the analytic
hypotheses.
-/

import P.SpecialSubvarieties.M.MixedShimuraHeightsAssembly
import P.SpecialPoints.O.OrderedLevelsAndLocalDescent
import P.SpecialPoints.S.SimultaneousConeDescent

set_option autoImplicit false
namespace ZilberPinkAssembly4
open PureShimuraBounds2 PureShimuraBounds2.J FinitenessBranchBridge
theorem additional_statement (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : uniformBoundsForModels :=
  have o := to_combined_input h
  FinitenessProof.ChartBounds.allFunctions (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_analytic_frame_coordinates o) (exists_bezout_on_zero_locus o) (theta_height_parallelogram_bounds4 o) (general_statement h) (basic_companion h)
theorem additional_companion (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : AdmissibleCondition :=
  have o := to_combined_input h
  FinitenessProof.WronskianPowerBounds.additional_companion (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_analytic_frame_coordinates o) (exists_bezout_on_zero_locus o) (component_bounds_transfer o)
end ZilberPinkAssembly4
