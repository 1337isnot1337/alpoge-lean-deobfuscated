/- Reading edition
Combines canonical height, local expansion, supplement and successor-step inputs to deduce
the imported heights statement and the ordered levels statement from the analytic number
theory hypotheses.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssemblyPart2
import P.SpecialPoints.H.HomogeneousFormsAndCoordinateEstimates
import P.SpecialPoints.O.OrderedLevelReductionAssembly
import P.SpecialPoints.C.CoordinateDescentAndOrbitTransfer

set_option autoImplicit false
namespace ZilberPinkAssembly4
open PureShimuraBounds2 PureShimuraBounds2.J FinitenessBranchBridge
theorem importedMixedShimuraHeightsProof (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : EffectiveMixedShimuraModelForm :=
  have o := to_combined_input h
  Q.H.importedMixedShimuraHeightsProof (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_analytic_frame_coordinates o) (exists_bezout_on_zero_locus o) (theta_height_parallelogram_bounds4 o) (general_companion h)
theorem basic_companion (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : OrderedLevels :=
  have o := to_combined_input h
  with_iterated_reduction_inputs h fun F k => FinitenessProof.ordered_levels_of_reduction_inputs o (FinitenessProof.ChartBounds.grading_rep (canonical_heights_finiteness o) (local_analytic_frame_coordinates o) (bounded_coordinate_descent2 o) (exists_bezout_on_zero_locus o) (FinitenessProof.hProd5 o)) F (k 0 (by decide)).1.inducedMap.1
    (one_le_second_constant F ▸ (k 3 (by decide)).2.1) (scaled_second_constant_le_aux F ▸ (k 4 (by decide)).2.1) (scaled_second_constant_le_aux F ▸ (k 4 (by decide)).1)
end ZilberPinkAssembly4
