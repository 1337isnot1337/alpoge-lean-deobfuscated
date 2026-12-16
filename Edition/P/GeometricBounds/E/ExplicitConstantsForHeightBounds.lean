/- Reading edition
Instantiates the field arithmetic inputs and pole dimension facts from component results
and shows a height inequality holds with both constants equal to 1 + 1/(s+1) for some
offset.
-/

import P.GeometricBounds.P.PointedCurveFieldRealization
import P.GeometricBounds.E.ExplicitFunctionFieldHeightBound
import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

namespace ArithmeticCore.MilnorWood2.Algebra3

theorem field_arithmetic_inputs : FieldArithmeticInputs :=
  have s := Field.function_field_reduction_steps
  have p := s.place_properties s.closure
  ⟨s.closure, p, s.closureBound s.closure p, s.order_nonpos_and_gap_encard_eq Genus2.LaurentFiltrations.gradedFamily s.closure p (s.closureBound s.closure p),
    Field.scheme_geometric_inputs, Field.PoleBoundedDimension.riemann_roch_genus_realization⟩

theorem closing_condition : Field.PoleBoundedDimension.PolePowerDimensionEstimate ∧ Field.PoleBoundedDimension.IdealPoleDimensionFormula :=
  ⟨Field.PoleBoundedDimension.riemann_roch_genus_steps.slope Field.function_field_reduction_steps.closure, Field.PoleBoundedDimension.riemann_roch_genus_steps.hCurve3 Genus2.LaurentFiltrations.gradedFamily⟩

theorem exists_height_offset (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, WeightedDifferentialHeightBound g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (uniform_iff_weighted_height_bound _ _ _ _).1 (reciprocalTaylorHeight s g pos le)⟩

end ArithmeticCore.MilnorWood2.Algebra3
