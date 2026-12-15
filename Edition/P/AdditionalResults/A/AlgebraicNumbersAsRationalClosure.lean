/- Reading edition
Introduces a type abbreviation for the field of algebraic numbers as an algebraic closure
of the rational numbers.
-/

import Mathlib

open Module NumberField IntermediateField
open scoped WithZero
noncomputable section
namespace AlgebraicNumberField

abbrev AlgNumbers := AlgebraicClosure ℚ

end AlgebraicNumberField

end
