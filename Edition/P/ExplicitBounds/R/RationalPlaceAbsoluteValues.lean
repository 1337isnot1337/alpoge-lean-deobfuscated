/- Reading edition
Defines the absolute value on rationals indexed by an optional prime, the real absolute
value at infinity and the p-adic norm otherwise.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace ArithBounds.RationalHeights

def ratPlaceAbs (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

end ArithBounds.RationalHeights
