/- Reading edition
Defines the abc conjecture as a proposition. For every ε>0 some K bounds c ≤
K·rad(abc)^(1+ε) for all coprime positive a, b with a+b=c.
-/

module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory

def AbcWithArbitraryConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end AuxiliaryTheory
