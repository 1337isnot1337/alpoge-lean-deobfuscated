/- Reading edition
P.M13568 · Completing the d-th power of an integer polynomial

Let P have degree d ≥ 2, leading coefficient a and next coefficient b. There is an integer
polynomial R of degree at most d − 2 with
  d^d a^(d − 1) P(x) = (dax + b)^d + R(dax + b) for every integer x.
For P = 3x² + x + 5 this is 12 P(x) = (6x + 1)² + 59. For d = 2 the polynomial R is constant.

The factor d^d a^(d − 1) clears the denominators (source lines 42–51). Put z = dax. For i < d
the term a_i x^i becomes a_i d^(d − i) a^(d − 1 − i) z^i, with nonnegative exponents, and the
leading term becomes z^d.

Now put w = z + b, so z = w − b. The remainder is defined in lines 10–13 as
  R(w) = (w − b)^d − w^d + Σ a_i d^(d − i) a^(d − 1 − i) (w − b)^i, summed over i < d.
It has degree at most d − 2 (lines 15–33). The coefficient of w^d cancels. The coefficient of
w^(d − 1) is −db from (w − b)^d, and +db from the term i = d − 1, whose factor is b · d. The
shift by b is chosen to make these two cancel.

P.M62777 uses this with P(x) = n!, where the bound deg R ≤ d − 2 is decisive.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open Polynomial

private noncomputable def depressionRemainder (P : ℤ[X]) : ℤ[X] :=
  (X + C (-P.coeff (P.natDegree - 1))) ^ P.natDegree - X ^ P.natDegree +
    ∑ i ∈ Finset.range P.natDegree, C (P.coeff i * (P.natDegree : ℤ) ^ (P.natDegree - i) *
      P.leadingCoeff ^ (P.natDegree - 1 - i)) * (X + C (-P.coeff (P.natDegree - 1))) ^ i

private theorem natDegree_depressionRemainder_le (P : ℤ[X]) (hP : 2 ≤ P.natDegree) :
    (depressionRemainder P).natDegree ≤ P.natDegree - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  simp only [depressionRemainder, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, coeff_X_pow]
  set d := P.natDegree
  rcases (show N = d - 1 ∨ d ≤ N by omega) with rfl | hN
  · rw [Finset.sum_eq_single (d - 1), Nat.choose_symm (by omega), show d - (d - 1) = 1 by omega]
    · simp [show d - 1 ≠ d by omega]
    · intro i hi hIdx
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
      simp
    · simp [show 0 < d by omega]
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]; simp]
    rcases hN.eq_or_lt with rfl | hN
    · simp
    · simp [Nat.choose_eq_zero_of_lt hN, hN.ne']

theorem polynomial_depression_identity : PolynomialDepressionIdentity := by
  intro P hP
  refine ⟨depressionRemainder P, natDegree_depressionRemainder_le P hP, fun x => ?_⟩
  simp only [depressionRemainder, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul]
  set d := P.natDegree
  set a := P.leadingCoeff
  have key : ∀ i ∈ Finset.range d, (d : ℤ) ^ d * a ^ (d - 1) * (P.coeff i * x ^ i) =
      P.coeff i * d ^ (d - i) * a ^ (d - 1 - i) * (d * a * x) ^ i := by
    intro i hi
    have hi : i < d := Finset.mem_range.1 hi
    have hdi : (d : ℤ) ^ d = d ^ (d - i) * d ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
    have hai : a ^ (d - 1) = a ^ (d - 1 - i) * a ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hdi, hai]
    ring
  have ha : a ^ (d - 1) * a = a ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [add_neg_cancel_right, eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum,
    Finset.sum_congr rfl key, coeff_natDegree]
  linear_combination (d : ℤ) ^ d * x ^ d * ha

end ArithmeticResults
