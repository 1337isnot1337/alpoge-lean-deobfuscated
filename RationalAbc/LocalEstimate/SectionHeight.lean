import RationalAbc.LocalEstimate.SectionRows
import RationalAbc.LocalEstimate.SectionKernel
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Entrywise bounds for the integral graph matrix

Project 11, P.M24916:109–122 and P.M66684:99–104. In the affine case,
Taylor expansion at n gives the inverse of the change-of-basis
matrix over ℤ itself. Each entry in column j is a binomial coefficient
times a power of n. The identity block of the graph costs at most one.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open Polynomial

variable {e k H : ℕ}

theorem origin_inverse (n : ℤ) (e : ℕ) : (origin n e)⁻¹ = origin (-n) e := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have low : (taylor n (X ^ (j : ℕ))).degree < e := by
    rw [degree_taylor, degree_X_pow]
    exact_mod_cast j.isLt
  have poly := sum_taylor_eq (X ^ (j : ℕ)) n
  rw [← sum_fin _ (by simp) low, taylor_X_pow] at poly
  have coeff := congrArg (fun p : ℤ[X] => p.coeff i) poly
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] at coeff
  rw [Matrix.mul_apply, Matrix.one_apply, ← coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [origin, origin, neg_neg, map_neg, ← sub_eq_add_neg, mul_comm]

theorem origin_bound (hH : 1 ≤ H) {n : ℤ} (bound : |n| ≤ (H : ℤ)) (i j : Fin e) :
    |(origin n e)⁻¹ i j| ≤ (2 * (H : ℤ)) ^ (e - 1) := by
  rw [origin_inverse, origin, neg_neg, coeff_X_add_C_pow, abs_mul, abs_pow,
    abs_of_nonneg (Int.natCast_nonneg _), mul_comm, mul_pow]
  have big : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have bin : ((j.val.choose i.val : ℕ) : ℤ) ≤ (2 : ℤ) ^ (e - 1) := by
    have b := (Nat.choose_le_two_pow j.val i.val).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show j.val ≤ e - 1 by omega))
    exact_mod_cast b
  exact mul_le_mul bin ((pow_le_pow_left₀ (abs_nonneg _) bound _).trans
    (pow_le_pow_right₀ big (by omega))) (by positivity) (by positivity)

theorem rows_bound (N : Fin k → ℤ) (ρ e : ℕ) (hH : 1 ≤ H) (bound : ∀ v, |N v| ≤ H)
    (i : Fin k × Fin (2 * ρ)) (j : Fin e) :
    |rows N ρ e i j| ≤ (2 * (H : ℤ)) ^ (e - 1) := by
  rw [rows]
  split_ifs
  · exact origin_bound hH (bound _) _ _
  · rw [abs_zero]
    positivity

theorem graph_bound (N : Fin k → ℤ) (ρ e : ℕ) (hH : 1 ≤ H) (bound : ∀ v, |N v| ≤ H)
    (i : Fin k × Fin (2 * ρ)) (j : Fin e ⊕ (Fin k × Fin (2 * ρ))) :
    |((graphMatrix (rows N ρ e) i j : ℤ) : ℝ)| ≤ (2 * (H : ℝ)) ^ (e - 1) := by
  cases j with
  | inl j =>
    change |(rows N ρ e i j : ℝ)| ≤ _
    exact_mod_cast rows_bound N ρ e hH bound i j
  | inr j =>
    have base : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
    have unit : (1 : ℝ) ≤ (2 * (H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
    by_cases eq : i = j
    · simpa [graphMatrix, Matrix.one_apply, eq] using unit
    · simpa [graphMatrix, Matrix.one_apply, eq] using zero_le_one.trans unit

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
