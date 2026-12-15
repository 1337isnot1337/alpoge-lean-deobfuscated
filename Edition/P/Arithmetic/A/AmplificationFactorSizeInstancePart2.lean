/- Reading edition
Constructs a size instance from the amplification factor by proving its cubic lower bound
and states the scale conditions for bounded dimensions and stage counts.
-/

import P.Arithmetic.P.ParametricTupleRuleSystemsPart2
import P.Arithmetic.E.ExplicitTowerGrowthConstantsPart2

namespace ArithmeticCore.ConstantTuple2.Sized2

@[reducible] def amplificationSize (a : ℕ) : Size2 where
  sz := TowerConstants2.amplificationFactor a
  hundred_le_lam k := by
    have h : (2 * k + 2) ^ 8 ≤ TowerConstants2.amplificationFactor a k :=
      Nat.pow_le_pow_right (by omega) ((show 8 ≤ 3 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega

def AmplifiedScaleBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @ScaleBounds3 (amplificationSize a) ι κ φ _ _ _ n s k

end ArithmeticCore.ConstantTuple2.Sized2
