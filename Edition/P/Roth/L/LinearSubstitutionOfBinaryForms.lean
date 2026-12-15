/- Reading edition
Defines the binary form obtained from an integral form F by substituting the linear change
of variables (aX+bY, cX+eY).
-/

module
public import P.Roth.B.BinaryFormGrowthBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def linearChange (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end ArithmeticCore.Roth2
