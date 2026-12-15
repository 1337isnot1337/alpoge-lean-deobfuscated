/- Reading edition
Establishes nonnegativity and bounds for the house of sums, products, powers and integer
casts used in coordinate polynomial estimates.
-/

import P.Arithmetic.D.DegreeDependentCoefficientScaling

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace IntegerCoordinatePolynomials
open AuxiliaryTheory MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le2 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem hTermNonneg3 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_sum_le2 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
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
    exact (house_mul_le2 _ _).trans (mul_le_mul_of_nonneg_right ih (hTermNonneg3 _))

end House

end IntegerCoordinatePolynomials

end ArithmeticCore
