/- Reading edition
Proves a reindexing of antidiagonal sums and the Newton identities relating elementary
symmetric polynomials to power sums, then uses them over the algebraic closure to
establish a first-order lift statement.
-/

import P.AdditionalResults.D.DualInternalImportBarrel
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.NewtonIdentityLift

open Finset

theorem sum_antidiagonal_lt_eq_sum_range {F : Type} [AddCommMonoid F] (g : ℕ → ℕ → F) (j : ℕ) :
    ∑ a ∈ antidiagonal j with a.1 < j, g a.1 a.2 = ∑ i ∈ range j, g i (j - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [lt_irrefl, ite_false, add_zero]
  exact Finset.sum_congr rfl fun i hi => by simp [mem_range.1 hi]

theorem newton_identity_esymm {ι F : Type} [Fintype ι] [Field F] (x : ι → F) (j : ℕ) :
    (j : F) * ((-1) ^ j * (univ.val.map x).esymm j) =
      -∑ i ∈ range j, (-1) ^ i * (univ.val.map x).esymm i * ∑ t, x t ^ (j - i) := by
  have h := congrArg (MvPolynomial.aeval (R := F) x) (MvPolynomial.mul_esymm_eq_sum ι F j)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  rw [sum_antidiagonal_lt_eq_sum_range (fun a b => (-1) ^ a * (univ.val.map x).esymm a * ∑ t, x t ^ b) j] at h
  have hNegOnePow : ((-1 : F) ^ j) * (-1) ^ (j + 1) = -1 := by
    rw [← pow_add, Odd.neg_one_pow ⟨j, by ring⟩]
  linear_combination (-1 : F) ^ j * h +
    (∑ i ∈ range j, (-1) ^ i * (univ.val.map x).esymm i * ∑ t, x t ^ (j - i)) * hNegOnePow

end NewtonIdentityLift

open Module Polynomial Finset

theorem first_order_lift_holds : TraceRecurrenceAndAnnihilation2 := by
  intro k K _ _ _ _ _ φ
  classical
  let F := AlgebraicClosure k
  let x : (K →ₐ[k] F) → F := fun σ => σ φ
  let s : Multiset F := univ.val.map x
  let E : ℕ → F := fun j => (-1) ^ j * s.esymm j
  have hP : ∀ m : ℕ, algebraMap k F (Algebra.trace k K (φ ^ m)) = ∑ σ, x σ ^ m := by
    intro m
    rw [trace_eq_sum_embeddings (E := F)]
    simp [x, map_pow]
  have hrec : ∀ j : ℕ, (j : F) * E j =
      -∑ i ∈ range j, E i * algebraMap k F (Algebra.trace k K (φ ^ (j - i))) := by
    intro j
    simp only [hP]
    exact NewtonIdentityLift.newton_identity_esymm x j
  have hE0 : E 0 = 1 := by simp [E]
  have hmem : ∀ j, E j ∈ (algebraMap k F).range := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hE0]
        exact one_mem _
      · have hJNeZero : algebraMap k F (j : k) ≠ 0 := (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hj.ne')
        have h := hrec j
        rw [← map_natCast (algebraMap k F) j] at h
        have hERec : E j = -(algebraMap k F (j : k))⁻¹ *
            ∑ i ∈ range j, E i * algebraMap k F (Algebra.trace k K (φ ^ (j - i))) := by
          rw [neg_mul, ← mul_neg, ← h, ← mul_assoc, inv_mul_cancel₀ hJNeZero, one_mul]
        rw [hERec, ← map_inv₀]
        exact mul_mem (neg_mem (RingHom.mem_range_self _ _))
          (sum_mem fun i hi => mul_mem (ih i (mem_range.1 hi)) (RingHom.mem_range_self _ _))
  have hex : ∀ j, ∃ a : k, algebraMap k F a = E j := fun j => RingHom.mem_range.1 (hmem j)
  choose e he using hex
  have hinj := (algebraMap k F).injective
  refine ⟨e, hinj ?_, fun j => hinj ?_, ?_⟩
  · rw [he, hE0, map_one]
  · simp only [map_mul, map_neg, map_sum, map_natCast, he]
    exact hrec j
  · have hcard : Fintype.card (K →ₐ[k] F) = finrank k K := AlgHom.card k K F
    obtain ⟨σ₀⟩ : Nonempty (K →ₐ[k] F) :=
      Fintype.card_pos_iff.1 (hcard ▸ Module.finrank_pos)
    have hs : Multiset.card s = finrank k K := by simp [s, hcard]
    have key : σ₀ (∑ j ∈ range (finrank k K + 1), e j • φ ^ (finrank k K - j)) = 0 := by
      simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, he]
      calc ∑ j ∈ range (finrank k K + 1), E j * σ₀ φ ^ (finrank k K - j)
          = eval (x σ₀) (s.map fun t => X - C t).prod := by
            rw [Multiset.prod_X_sub_X_eq_sum_esymm, hs, eval_finsetSum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [E, x, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X]
            ring
        _ = 0 := by
            rw [eval_multiset_prod]
            apply Multiset.prod_eq_zero
            refine Multiset.mem_map.2 ⟨X - C (x σ₀), Multiset.mem_map.2
              ⟨x σ₀, Multiset.mem_map.2 ⟨σ₀, by simp, rfl⟩, rfl⟩, ?_⟩
            simp
    exact (map_eq_zero_iff σ₀ (RingHom.injective (σ₀ : K →+* F))).1 key

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
