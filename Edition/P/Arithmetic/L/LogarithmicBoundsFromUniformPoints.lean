/- Reading edition
Applies the uniform points bound to obtain a birational Ackermann estimate and extracts
four logarithmic height consequences, including the general and hyperbolic cases.
-/

import P.Arithmetic.H.HeightTransferFromBirationalBounds
import P.UniformPoints.E.ExplicitPointBoundAssembly

namespace ArithmeticCore.ProjectiveHeights2

theorem birational_ack_bound : Birational2 fun n => ack 9 (n + 1) := fun n => UniformPoints2.Top.explicit_constants_form n _ le_rfl

theorem importedLogarithmicGeneralBound : ImportedGeneralCase := (cases_of_input_bound birational_ack_bound).1.1

theorem importedLogarithmicSpecialBound : ImportedLogarithmicSpecialAck := (cases_of_input_bound birational_ack_bound).1.2.1

theorem importedLogarithmicHyperbolicBound : Hyperbolic2 := (cases_of_input_bound birational_ack_bound).1.2.2.1

theorem imported_height_final_tail : IsUniformSignNetwork := (cases_of_input_bound birational_ack_bound).1.2.2.2

end ArithmeticCore.ProjectiveHeights2
