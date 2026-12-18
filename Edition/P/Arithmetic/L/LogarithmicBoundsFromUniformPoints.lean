/- Reading edition
Applies the uniform points bound to obtain a birational Ackermann estimate and
extracts bounds for the general, special, hyperbolic and projected tuple cases.
-/

import P.Arithmetic.H.HeightTransferFromBirationalBounds
import P.UniformPoints.E.ExplicitPointBoundAssembly

namespace ArithmeticCore.ProjectiveHeights2

theorem birational_ack_bound : Birational2 fun n => ack 9 (n + 1) := fun n => UniformPoints2.Top.explicit_constants_form n _ le_rfl

theorem projectiveGeneralBound : ImportedGeneralCase := (cases_of_input_bound birational_ack_bound).1.1

theorem projectiveSpecialBound : ImportedProjectiveSpecialAck := (cases_of_input_bound birational_ack_bound).1.2.1

theorem projectiveHyperbolicBound : Hyperbolic2 := (cases_of_input_bound birational_ack_bound).1.2.2.1

theorem projected_tuple_height_bound_ack : ProjectedTupleHeightBoundAck := (cases_of_input_bound birational_ack_bound).1.2.2.2

end ArithmeticCore.ProjectiveHeights2
