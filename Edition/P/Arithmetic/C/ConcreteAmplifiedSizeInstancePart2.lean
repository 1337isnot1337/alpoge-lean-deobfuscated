/- Reading edition
Constructs a concrete size instance from an amplification factor, verifying the cubic
lower bound, and defines the proposition that this instance satisfies the scale bounds for
all sufficiently large parameters.
-/

import P.Arithmetic.S.StagedRuleSystemConstructionPart2
import P.Arithmetic.E.ExplicitAbcReductionChainPart2

namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing

@[reducible] def amplifiedSize3 (a : ℕ) : Size2 where
  sz := HasUniformCoordinateApproximation.amplificationFactor a
  hundred_le_lam k := by
    have h : (2 * k + 2) ^ 8 ≤ HasUniformCoordinateApproximation.amplificationFactor a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  exists_bounded_coeffs_det_ne_zero d n M := min (PolynomialElimination.gridBound d n M) (dimensionDepthBound d n M)
  le_right _ _ _ := min_le_right _ _

def AmplifiedScaleBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @ScaleBounds3 (amplifiedSize3 a) ι κ φ _ _ _ n s k

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
