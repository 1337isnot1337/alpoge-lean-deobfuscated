/- Reading edition
Combines a coefficient-based upper bound for integer polynomial values with a bound on the
argument in terms of the coefficient bound and absolute value.
-/

module

public import P.Consequences.E.EffectiveArithmeticCorollaryFramework

@[expose] public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

open Polynomial Finset

private theorem abs_eval_le_of_coeff_bound (P : ℤ[X]) (M : ℕ) (hM : ∀ i, |P.coeff i| ≤ (M : ℤ)) (x : ℤ) :
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree := by
  rw [eval_eq_sum_range]
  calc |∑ i ∈ range (P.natDegree + 1), P.coeff i * x ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i * x ^ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (P.natDegree + 1), (M : ℤ) * max 1 |x| ^ P.natDegree := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      gcongr
      · exact hM i
      · calc |x| ^ i ≤ max 1 |x| ^ i := by gcongr; exact le_max_right _ _
          _ ≤ max 1 |x| ^ P.natDegree :=
            pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

private theorem abs_input_le_coeff_bound_add_eval (P : ℤ[X]) (M : ℕ) (hd : 1 ≤ P.natDegree)
    (hM : ∀ i, |P.coeff i| ≤ (M : ℤ)) (x : ℤ) : |x| ≤ M + |P.eval x| := by
  by_contra! h
  set d := P.natDegree
  set t := |x|
  set S := ∑ i ∈ range d, t ^ i
  have hS : 1 ≤ S := calc
    (1 : ℤ) = t ^ 0 := (pow_zero t).symm
    _ ≤ S := single_le_sum (f := (t ^ ·)) (fun i _ => by positivity) (mem_range.mpr hd)
  have hlead : 1 ≤ |P.leadingCoeff| :=
    Int.one_le_abs (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd))
  have hsplit : P.leadingCoeff * x ^ d = P.eval x - ∑ i ∈ range d, P.coeff i * x ^ i := by
    rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree]
    ring
  have hSumBound : |∑ i ∈ range d, P.coeff i * x ^ i| ≤ M * S := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hM i) (by positivity)
  have hGeomSum : (t - 1) * S = t ^ d - 1 := mul_geom_sum t d
  have key : t ^ d ≤ t ^ d - 1 :=
    calc t ^ d ≤ |P.leadingCoeff| * t ^ d := le_mul_of_one_le_left (by positivity) hlead
      _ = |P.eval x - ∑ i ∈ range d, P.coeff i * x ^ i| := by rw [← hsplit, abs_mul, abs_pow]
      _ ≤ |P.eval x| + M * S := (abs_sub _ _).trans (by gcongr)
      _ ≤ (M + |P.eval x|) * S := by nlinarith [abs_nonneg (P.eval x)]
      _ ≤ (t - 1) * S := by gcongr; omega
      _ = t ^ d - 1 := hGeomSum
  omega

theorem polynomial_evaluation_bounds : PolynomialEvaluationBounds :=
  fun P M hd hM x => ⟨abs_eval_le_of_coeff_bound P M hM x, abs_input_le_coeff_bound_add_eval P M hd hM x⟩

end ArithmeticResults.EffectiveArithmeticCorollaries
