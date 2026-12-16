/- Reading edition
Assembles the bundled curve prerequisites structure from previously established field
facts, Laurent filtration cells and closure results.
-/

import P.GeometricBounds.F.FunctionFieldEstimateAssembly
import P.GeometricBounds.A.AuxiliaryParameterAssembly
import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.Curves.F.FieldArithmeticInputConstruction
import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

theorem curve_prerequisites_assembly : ExtendedFieldInputs :=
  have s := Field.function_field_reduction_steps
  have c := Genus2.LaurentFiltrations.gradedFamily
  have p := s.place_properties s.closure
  ⟨field_arithmetic_inputs, c, p, s.closureBound s.closure p, s.order_nonpos_and_gap_encard_eq c s.closure p (s.closureBound s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular field_arithmetic_inputs.surjective_to_field (s.parameter s.closure s.regular field_arithmetic_inputs.surjective_to_field),
    Field.PoleBoundedDimension.riemann_roch_genus_steps.top c s.closure p⟩

end ArithmeticCore.SmoothCurveData
