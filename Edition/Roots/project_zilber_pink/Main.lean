/- Reading edition
Proves the ordinary abc inequality with a constant depending on the positive real exponent
increment.
-/

import P.Auxiliary.A.AbcConjectureFromWittGeometry

open UniqueFactorizationMonoid

theorem ordinary_abc :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  AuxiliaryTheory.abc_with_arbitrary_constant
