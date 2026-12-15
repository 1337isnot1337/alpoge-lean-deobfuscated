/- Reading edition
Defines a pair of Witt vectors by evaluating two auxiliary integer polynomials and
multiplying each value by the corresponding unit variable raised to r.
-/

import P.Arithmetic.A.AuxiliaryTensorPowerPolynomials
import P.CoordinateModels.S.SevenSlotEmbeddingControl

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels (sig)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

namespace AuxiliaryWittPair

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def base_proof : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K AuxVar2.unitA ^ r * aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r),
    wittVariables p (auxVarDepth r m) K AuxVar2.unitB ^ r * aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r)]

end AuxiliaryWittPair
open AuxiliaryWittPair

end ArithmeticCore.A
