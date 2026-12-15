/- Reading edition
Derives bounds for the house of products, finite sums, integer casts and powers from norm
inequalities for the canonical embedding.
-/

import P.Arithmetic.D.DegreeDependentCoefficientScaling

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace BezoutDenominator
open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le2 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg3 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_sum_le3 {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s,
    house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem hBase4 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le2 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using hBase4
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le2 _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg3 _))

end BezoutDenominator

end ArithmeticCore
