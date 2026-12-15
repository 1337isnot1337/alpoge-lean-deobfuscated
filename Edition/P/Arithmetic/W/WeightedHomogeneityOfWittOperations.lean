/- Reading edition
Derives weighted homogeneity of Witt addition and multiplication polynomials from the
corresponding identities for substituted Witt polynomials.
-/

import Mathlib

section

open Polynomial

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc

section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

theorem weighted_homogeneous_of_witt_bind {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hSumWeightedHomogeneous : IsWeightedHomogeneous w (∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w
      (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hSumWeightedHomogeneous)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def wittPairWeight (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem renamed_witt_polynomial_weighted_homogeneous (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (wittPairWeight p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (wittPairWeight p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (wittPairWeight p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [wittPairWeight]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem is_weighted_homogeneous_witt_add (δ n : ℕ) :
    IsWeightedHomogeneous (wittPairWeight p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine weighted_homogeneous_of_witt_bind p (wittPairWeight p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := renamed_witt_polynomial_weighted_homogeneous p δ δ 0 n
    have h1 := renamed_witt_polynomial_weighted_homogeneous p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

theorem witt_mul_weighted_homogeneous (δ ε n : ℕ) :
    IsWeightedHomogeneous (wittPairWeight p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine weighted_homogeneous_of_witt_bind p (wittPairWeight p δ ε) (δ + ε)
      (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := renamed_witt_polynomial_weighted_homogeneous p δ ε 0 n
    have h1 := renamed_witt_polynomial_weighted_homogeneous p δ ε 1 n
    rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

variable {p} {σ k : Type} [CommRing k]

end Weights

end ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc
