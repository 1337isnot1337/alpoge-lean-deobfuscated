/- Reading edition
Defines two integer polynomials combining tensor powers, auxiliary q variables and powers
of the unit variables through a sum and a difference.
-/

import P.Arithmetic.A.AuxiliaryVariableDepth

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

def auxTensorSum (r : ℕ) : MvPolynomial (AuxVar2 r) ℤ :=
  scale2 r 0 * (scale2 r 2 * X (AuxVar2.q 1) + X AuxVar2.unitB ^ r * scale2 r 1 * X (AuxVar2.q 2))
def auxTensorDifference (r : ℕ) : MvPolynomial (AuxVar2 r) ℤ :=
  scale2 r 1 * (scale2 r 2 * X (AuxVar2.q 0) - X AuxVar2.unitA ^ r * scale2 r 0 * X (AuxVar2.q 2))

end ArithmeticCore.A
