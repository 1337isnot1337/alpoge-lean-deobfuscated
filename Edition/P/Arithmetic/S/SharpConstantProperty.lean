/- Reading edition
Apply the normalized discriminant bound to a squarefree polynomial. For a large admissible
box, the count of k-free values differs from the predicted count by at most |box| / (b + 1).
-/

import P.Arithmetic.E.ExplicitPolynomialValueApplications

namespace ArithmeticCore.Effective.SharpConstantFact

open ArithmeticResults ArithmeticResults.PolynomialSieveBounds

theorem power_free_box_density_of_sharp_constant :
    EffectivePowerFreeBoxDensity (powerFreeBoxThreshold (composedConstSharp polynomialTransferDenominator polynomialTransferConstant ImportedConstants.importedSharpConstant)) :=
  multivariate_parametric_bound _ PolynomialValueApplications.normalized_discriminant_polynomial_bound

end ArithmeticCore.Effective.SharpConstantFact
