/- Reading edition
Defines a statement that the places of ℚ agree with standard absolute values, are
nonarchimedean at primes, and satisfy the product formula with total logarithmic size at
most twice the height. Warning: `stageFactor` is the absolute value at a place of ℚ,
not a stage factor.
-/

import P.ExplicitBounds.D.DerivationAndRationalPlaceStatements
import P.ExplicitBounds.D.DeterminantVolumesAndLieFrames

section

noncomputable section
namespace ArithBounds.RationalHeights.RationalPlaces
open Module StatementData Filter RationalHeights.ArithmeticFoundations

def stageFactor (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def rationalPlacesFacts : Prop := (∀ w x, stageFactor w x = ratPlaceAbs w x) ∧ (∀ q, IsNonarchimedean (stageFactor (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (ratPlaceAbs w x)).Finite ∧ ∑ᶠ w,
    Real.log (ratPlaceAbs w x) = 0 ∧ ∑ᶠ w, |Real.log (ratPlaceAbs w x)| ≤ 2 * ht x

end ArithBounds.RationalHeights.RationalPlaces
