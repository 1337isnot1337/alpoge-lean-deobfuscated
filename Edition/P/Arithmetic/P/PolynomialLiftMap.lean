/- Reading edition
Defines the lift of a point by evaluating a family of multivariate polynomials at it,
producing a new coordinate vector over the same field.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)

end ArithmeticCore.UltraproductHeights
