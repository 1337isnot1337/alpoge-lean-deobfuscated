/- Reading edition
Defines the concrete rational bivariate polynomial X² − (x0⁶ − x1⁶) and states the data
predicate asserting that it satisfies the weight-three degree-two admissibility
conditions.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatements

namespace ArithmeticCore.D
open Polynomial

noncomputable def sexticHyperellipticPoly : (BinaryPolynomial ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def SexticHyperellipticData : Prop := WeightedCurveData 3 2 sexticHyperellipticPoly 1 0 0

end ArithmeticCore.D
