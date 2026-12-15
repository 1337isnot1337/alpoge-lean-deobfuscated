/- Reading edition
Relates normalized tangent minors to selected column matrices, bounds local contributions
at each place by determinant comparisons, and sums them to obtain the projective level
reduction.
-/

import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import P.Arithmetic.L.LocalNormalizationAndLogHeightEstimatesPart2
import P.Arithmetic.P.PointBoundStageStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2
open NumberField Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.UniformExplicitBoundsForm.LocalAgreementHeightBound
open ArithmeticCore.UniformExplicitBoundsForm (HasPadicCorrection order)

namespace TangentBoundFromDetBound
variable {F σ ι ι' : Type} [Field F] [Fintype σ] [DecidableEq σ]

def tangentLogMatrix (x : ι → F) (v : σ → ι → F) (I : σ → ι) : Matrix σ σ F :=
  Matrix.of fun s t => v s (I t) / x (I t)

theorem det_tangent_log_matrix (x : ι → F) (v : σ → ι → F) (I : σ → ι) :
    (tangentLogMatrix x v I).det = tangentLogMinor x v I := rfl

theorem coord_ne_zero_of_tangent_log_minor_ne_zero3 {x : ι → F} {v : σ → ι → F} {I : σ → ι} (hj : tangentLogMinor x v I ≠ 0) (t : σ) :
    x (I t) ≠ 0 := by
  intro ht
  apply hj
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s => ?_
  simp [ht]

omit [DecidableEq σ] in
theorem transported_minor_entry_eq {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'}
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) {I : σ → ι}
    (hx : ∀ t, x (I t) ≠ 0) (C : Matrix σ σ F) (a t : σ) :
    (C * Matrix.of v') a (f (I t)) / x' (f (I t)) = (C * tangentLogMatrix x v I) a t := by
  obtain ⟨h1, h2⟩ := hf _ (hx t)
  simp only [Matrix.mul_apply, Matrix.of_apply, tangentLogMatrix, h1, h2, Finset.sum_div, mul_div_assoc]

variable {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'} {I : σ → ι}

theorem log_minor_sub_card_sq_le_neg_log_det (w : AbsoluteValue F ℝ) (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l)
    (hj : tangentLogMinor x v I ≠ 0) (C : Matrix σ σ F) (hC : C.det ≠ 0) (hb : ∀ a l, w ((C * Matrix.of v') a l / x' l) ≤ 1) :
    Real.log (w (tangentLogMinor x v I)) - (Fintype.card σ : ℝ) ^ 2 ≤ -Real.log (w C.det) := by
  set n := Fintype.card σ
  have hM : ∀ a t, w ((C * tangentLogMatrix x v I) a t) ≤ 1 := fun a t => by
    rw [← transported_minor_entry_eq hf (coord_ne_zero_of_tangent_log_minor_ne_zero3 hj) C a t]
    exact hb _ _
  have hDetLe := Matrix.det_le hM
  rw [Matrix.det_mul, det_tangent_log_matrix, one_pow, nsmul_eq_mul, mul_one, map_mul] at hDetLe
  have hfac : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ Real.exp (n : ℝ) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (n : ℝ)]
      _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]
  have hLogBound28 := (Real.log_le_iff_le_exp (mul_pos (w.pos hC) (w.pos hj))).2 (hDetLe.trans hfac)
  rw [Real.log_mul (w.pos hC).ne' (w.pos hj).ne'] at hLogBound28
  linarith

open Classical in
theorem finite_weight_le [NumberField F] (hR : AbcCriteria.Compatibility.NonarchimedeanDetRankOneUpdateBound) (w : FinitePlace F)
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) (hj : tangentLogMinor x v I ≠ 0) (C : Matrix σ σ F)
    (hC : C.det ≠ 0) (hL : ∀ a, HasPadicCorrection w x' ((C * Matrix.of v') a)) :
    Real.log (w (tangentLogMinor x v I)) - (if ∃ t, w (x (I t)) ≠ 1 then logPrimeNorm w else 0) ≤ -Real.log (w C.det) := by
  have hx := coord_ne_zero_of_tangent_log_minor_ne_zero3 hj
  choose c hc using hL
  set g : σ → F := fun t => (order w (x (I t)) : F)
  set R : ℝ := if ∃ t, w (x (I t)) ≠ 1 then (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 1
  have hA : ∀ a t, w ((C * tangentLogMatrix x v I - vecMulVec c g) a t) ≤ 1 := fun a t => by
    have h := (hc a).2 (f (I t))
    rwa [transported_minor_entry_eq hf hx C a t, (hf _ (hx t)).1] at h
  have hR1 : 1 ≤ R := by
    simp only [R]
    split_ifs
    exacts [Nat.one_le_cast.2 (HeightOneSpectrum.one_lt_absNorm _).le, le_rfl]
  have hg : ∀ a t, w (c a * g t) ≤ R := fun a t => by
    by_cases h : ∃ t, w (x (I t)) ≠ 1
    · simp only [R, h, ↓reduceIte, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) (int_cast_place_le_one w _)).trans (hc a).1
    · have e := log_place_eq_neg_order_mul w (hx t)
      rw [not_not.1 fun h' => h ⟨t, h'⟩, Real.log_one, eq_comm, neg_eq_zero] at e
      have h0 : g t = 0 := Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (log_prime_norm_pos w).ne'))
      rw [h0, mul_zero, map_zero]
      exact zero_le_one.trans hR1
  set e := Fintype.equivFin σ
  have key := hR F w.1 _ (reindex e e (C * tangentLogMatrix x v I - vecMulVec c g)) (c ∘ e.symm) (g ∘ e.symm) R
    (FinitePlace.add_le w) hR1 (fun a k => hA _ _) (fun a k => hg _ _)
  have heq : reindex e e (C * tangentLogMatrix x v I - vecMulVec c g) + vecMulVec (c ∘ e.symm) (g ∘ e.symm) =
      reindex e e (C * tangentLogMatrix x v I) := by
    ext a k
    simp [vecMulVec_apply]
  rw [heq, det_reindex_self, det_mul, det_tangent_log_matrix, map_mul] at key
  have hLogBound28 := Real.log_le_log (mul_pos (w.1.pos hC) (w.1.pos hj)) key
  rw [Real.log_mul (w.1.pos hC).ne' (w.1.pos hj).ne'] at hLogBound28
  have hR' : Real.log R = if ∃ t, w (x (I t)) ≠ 1 then logPrimeNorm w else 0 := by
    simp only [R]
    split_ifs
    exacts [rfl, Real.log_one]
  rw [← hR']
  change Real.log (w C.det) + Real.log (w (tangentLogMinor x v I)) ≤ _ at hLogBound28
  linarith

end TangentBoundFromDetBound

open TangentBoundFromDetBound Classical in
theorem tangent_bound_from_det_bound_holds : TangentBoundFromDetBound := by
  intro hR F σ ι ι' _ _ _ _ _ x v x' v' f a b hf ha hb
  set T : FinitePlace F → ℝ := fun w => Real.log (w (tangentLogMinor x v (b w))) -
    if ∃ i, w (x (b w i)) ≠ 1 then logPrimeNorm w else 0 with hT
  have hfin : (Function.support T).Finite :=
    ((Set.finite_iUnion fun I : σ → ι => finite_log_place_support (tangentLogMinor x v I)).union
      (Set.finite_iUnion fun l => finite_log_place_support (x l))).subset fun w hw => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hnot
      have h2 : ¬ ∃ i, w (x (b w i)) ≠ 1 := fun ⟨i, hi⟩ =>
        hi (Real.eq_one_of_pos_of_log_eq_zero (w.1.pos (coord_ne_zero_of_tangent_log_minor_ne_zero3 (hb w) i)) (hnot.2 _))
      exact hw (by simp only [hT, hnot.1, h2, ↓reduceIte, sub_zero])
  refine ⟨hfin.toFinset, T, fun w => Real.log (w (tangentLogMinor x v (a w))) - (Fintype.card σ : ℝ) ^ 2,
    fun w hw => by simpa using hw, ?_, fun C hC =>
      ⟨fun w => finite_weight_le hR w hf (hb w) C hC, fun w => log_minor_sub_card_sq_le_neg_log_det w.1 hf (ha w) C hC⟩⟩
  have hsum : placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b =
      ∑ w : InfinitePlace F, w.mult * Real.log (w (tangentLogMinor x v (a w))) + ∑ w ∈ hfin.toFinset, T w := by
    rw [← finsum_eq_sum T hfin, placeLogSum]
    exact congrArg _ (finsum_congr fun w => by simp only [hT, logPrimeNorm]; congr)
  rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end ArithmeticCore.PointBounds2
