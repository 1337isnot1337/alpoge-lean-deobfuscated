/- Reading edition
Derives primitive recursiveness of binary natural number exponentiation from the primitive
recursive power function on paired inputs.
-/

import Mathlib

namespace AbelianVarietyArithmetic.ArithmeticAuxiliaries

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end AbelianVarietyArithmetic.ArithmeticAuxiliaries
