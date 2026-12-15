/- Reading edition
Applies the reduction to exterior differential tensors to establish the logarithmic
differential criterion for algebraic dependence over fields of characteristic zero.
-/

import P.Arithmetic.E.ExteriorTensorDependenceReduction
import P.Arithmetic.M.MainSmallPointsConclusions

namespace ArithmeticCore.hasBasicBound

theorem log_differential_dependence : logDifferentialDependence := ExteriorTensorReduction.log_dependence_of_tensor imports.log_power_ratio_dependence

end ArithmeticCore.hasBasicBound
