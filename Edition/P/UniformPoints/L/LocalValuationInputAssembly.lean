/- Reading edition
Combines supplementary hypotheses on adapted bases, valuation alternatives, and local
height inequalities to establish the required local valuation statement.
-/

import P.UniformPoints.V.ValuationChartsAndFilteredSectionBounds
import P.UniformPoints.L.LocalJacobianAndOrderCriteria
set_option autoImplicit false

namespace UniformPoints2.GrowthAndSpan.P

theorem assemble_local_valuation_statement (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (dichotomy3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) (coordBounds : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.P.LocalActivityOrderCriterion := by
  intro k K _ _ _ _ _ σ _ _ z D f μ O h D' m g e o f' hh e0
  exact local_bound_iff_integral_and_order left_supplement_of_base dichotomy3 dvr_of_transcendence_center shiftDerivation coordBounds f (UniformPoints2.P.order2 O) (fun _ _ _ u q => sup_order_eq_of_valuation_pow u q) (ceil_div_le_self m (μ O)) g o f' hh e0
end UniformPoints2.GrowthAndSpan.P
