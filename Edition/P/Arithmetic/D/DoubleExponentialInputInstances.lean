/- Reading edition
Establishes the input bound with the double-exponential function n ↦ 2^(2^(n+12)) and
extracts the general case, the left-tail height estimate and the hyperbolic case as
consequences.
-/

import P.Arithmetic.I.InputBoundConsequences
import P.Arithmetic.U.UniformPointsCertificateWiring

namespace ArithmeticCore.DoubleExpInput

theorem input_bound_double_exp : AdmissiblePathPair fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (CertificateWiring.c_final_certificate : UniformPoints2.CertificateWiring.AdmissiblePathPair) n k K z D a b c d μ T e f _ le_rfl

theorem importedLogarithmicGeneralBound : ImportedGeneralCase := (cases_of_input_bound input_bound_double_exp).1

theorem importedLogarithmicSpecialBound : ImportedLogarithmicSpecialAck := (cases_of_input_bound input_bound_double_exp).2.1

theorem importedLogarithmicHyperbolicBound : Hyperbolic2 := (cases_of_input_bound input_bound_double_exp).2.2

end ArithmeticCore.DoubleExpInput
