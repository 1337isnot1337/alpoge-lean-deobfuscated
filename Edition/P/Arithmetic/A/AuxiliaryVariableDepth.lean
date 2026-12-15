/- Reading edition
Defines the depth function on auxiliary variables by assigning the same value m + 1 to
every variable.
-/

import P.Arithmetic.H.HeightEliminationFramework

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

abbrev auxVarDepth (r m : ℕ) : AuxVar2 r → ℕ := fun _ => m + 1

end ArithmeticCore.A
