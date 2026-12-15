/- Reading edition
Defines the sum of absolute coefficients of an integer multivariate polynomial and proves
bounds for sums, products, and powers.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace ArithBounds
open MvPolynomial

variable {σ : Type}

def coeffL1Norm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem total_degree_monomial_le_sum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem coeff_l1_norm_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffL1Norm P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffL1Norm (P + Q) ≤ coeffL1Norm P + coeffL1Norm Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset support_add, coeff_l1_norm_eq_sum_of_support_subset Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coeff_l1_norm_neg (P : MvPolynomial σ ℤ) : coeffL1Norm (-P) = coeffL1Norm P := by
  simp [coeffL1Norm]

theorem coeff_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [coeffL1Norm]
  · simp [coeffL1Norm, support_monomial, hc]

theorem coeff_l1_norm_zero : coeffL1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffL1Norm]

theorem coeff_l1_norm_one : coeffL1Norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_l1_norm_monomial, Int.natAbs_one]

theorem coeff_l1_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffL1Norm (f j) :=
  Finset.le_sum_of_subadditive coeffL1Norm coeff_l1_norm_zero.le coeff_l1_norm_add_le s f

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : coeffL1Norm (P * Q) ≤ coeffL1Norm P * coeffL1Norm Q := by
  calc coeffL1Norm (P * Q)
      = coeffL1Norm (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coeff_l1_norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ =>
          (coeff_l1_norm_sum_le _ _).trans_eq <| by simp_rw [coeff_l1_norm_monomial]
    _ = coeffL1Norm P * coeffL1Norm Q := by
        simp_rw [coeffL1Norm, Finset.sum_mul_sum, Int.natAbs_mul]

theorem coeff_l1_norm_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coeffL1Norm (P ^ k) ≤ coeffL1Norm P ^ k := by
  induction k with
  | zero => simp [coeff_l1_norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_l1_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffL1Norm (f j) :=
  Finset.le_prod_of_submultiplicative coeffL1Norm coeff_l1_norm_one.le coeff_l1_norm_mul_le s f

theorem self_le_pow_of_two_le {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem coeff_l1_norm_const (c : ℤ) : coeffL1Norm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, coeff_l1_norm_monomial]

theorem coeff_l1_norm_var (i : σ) : coeffL1Norm (X i : MvPolynomial σ ℤ) = 1 :=
  coeff_l1_norm_monomial _ 1

end ArithBounds
