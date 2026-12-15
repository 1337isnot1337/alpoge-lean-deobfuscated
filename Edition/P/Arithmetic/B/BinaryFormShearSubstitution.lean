/- Reading edition
Defines the shear of a binary polynomial over a commutative ring by subtracting a scalar
multiple of the second variable from the first.
-/

import P.Arithmetic.W.WittBinaryFormSplittingCriterion
import P.Arithmetic.A.AbcHeightStatementsSubset

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def shearMatrix {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end ArithmeticCore.SquarefreeHomogeneousForm
