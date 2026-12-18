/- Reading edition
Combines the scheme setting result with the uniform differential height bound to obtain a
function field differential height bound with an explicit Ackermann-type constant
depending on the genus.
-/

import P.GeometricBounds.A.AuxiliaryParameterAssembly
import P.GeometricBounds.S.SchemeSettingFromBoundedCoordinates
import P.GeometricBounds.U.UniformDifferentialHeightAssembly
import P.GeometricBounds.P.PlaneCurveHeightResultsAssembly

namespace ArithmeticCore.MilnorWood2
open Genus2.LaurentFiltrations (gradedFamily)

theorem Field.scheme_geometric_inputs : Field.SchemeSetting2 :=
  Field.scheme_setting_of_bounded_coordinates (Field.function_field_reduction_steps.top gradedFamily ArithmeticModel.finite_place_facts).1 (PlaneCurveHeights.plane_curve_reduction_steps.smoothness gradedFamily)
    (PlaneCurveHeights.plane_curve_reduction_steps.goodReduction3 gradedFamily (PlaneCurveHeights.plane_curve_reduction_steps.smoothness gradedFamily))

theorem function_field_height_bound_explicit (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    FunctionFieldDifferentialBound g s (1 / (s + 1)) (nestedBound2 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.function_field_reduction_steps.top gradedFamily ArithmeticModel.finite_place_facts).2 Field.scheme_geometric_inputs g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (reciprocalTaylorHeight s g pos le)

end ArithmeticCore.MilnorWood2
