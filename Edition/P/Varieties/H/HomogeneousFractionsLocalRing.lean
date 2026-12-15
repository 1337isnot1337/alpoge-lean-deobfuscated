/- Reading edition
Relates scaled evaluation of homogeneous polynomials to division, compares valuations of
quotients, and builds the local ring of homogeneous fractions with denominators of maximal
valuation as the smallest suitable subalgebra.
-/

import Mathlib

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.G.halfSupportIntegral

variable {N m : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {l₀ l : Fin N}

theorem aeval_div_of_isHomogeneous3 {f : MvPolynomial (Fin N) K} (h : f.IsHomogeneous m) (c : R) :
    aeval (fun j => x j / c) f = aeval x f / c ^ m := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = m := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 hd)
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, this, mul_div_assoc]

theorem aeval_div_pow_mem (B : Subalgebra K R) {f : MvPolynomial (Fin N) K} (h : f.IsHomogeneous m) {c : R} (k : ∀ j, x j / c ∈ B) :
    aeval x f / c ^ m ∈ B := by
  rw [← aeval_div_of_isHomogeneous3 h]
  refine Algebra.adjoin_le (Set.range_subset_iff.2 k) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨f, rfl⟩

theorem div_mem_iff_valuation_le3 {a b : R} (hbNe5 : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hbNe5)]

theorem valuation_div_eq_one_iff {a b : R} (hbNe5 : b ≠ 0) : O.valuation (a / b) = 1 ↔ O.valuation a = O.valuation b := by
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 hbNe5)]

theorem le_of_pow_le_pow2 {a b : O.ValueGroup} (m0 : 0 < m) (h : a ^ m ≤ b ^ m) : a ≤ b := le_of_pow_le_pow_left₀ m0.ne' (by simp) h

theorem top (O : ValuationSubring R) (x0 : x ≠ 0) : ∃ l, x l ≠ 0 ∧ ∀ j, O.valuation (x j) ≤ O.valuation (x l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  have : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨l, h⟩ := Finite.exists_max fun j => O.valuation (x j)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 hi).trans_le (h i)), h⟩

theorem valuation_eq_max_of_ratios_mem (hMaxVal2 : ∀ j, O.valuation (x j) ≤ O.valuation (x l₀)) (n : x l ≠ 0) (h : ∀ j, x j / x l ∈ O) :
    O.valuation (x l) = O.valuation (x l₀) := (hMaxVal2 l).antisymm ((div_mem_iff_valuation_le3 n).1 (h l₀))

theorem ring (o : ∀ c, algebraMap K R c ∈ O) (n0 : x l₀ ≠ 0) (hMaxVal2 : ∀ j, O.valuation (x j) ≤ O.valuation (x l₀)) :
    ∃ B : Subalgebra K R, (∀ a, a ∈ B ↔ ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧
      O.valuation (aeval x g) = O.valuation (x l₀ ^ m) ∧ a = aeval x f / aeval x g) ∧
      (∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)) ∧ ∀ l, O.valuation (x l) = O.valuation (x l₀) →
        (∀ j, x j / x l ∈ B) ∧ ∀ B' : Subalgebra K R, (∀ a ∈ B', O.valuation a = 1 → a⁻¹ ∈ B') → (∀ j, x j / x l ∈ B') →
          B ≤ B' := by
  have hNeZero : ∀ {a : R} {m : ℕ}, O.valuation a = O.valuation (x l₀ ^ m) → a ≠ 0 := fun e =>
    (map_ne_zero _).1 (e.trans_ne ((map_ne_zero _).2 (pow_ne_zero _ n0)))
  have hValMul : ∀ {g g' : MvPolynomial (Fin N) K} {m m' : ℕ}, O.valuation (aeval x g) = O.valuation (x l₀ ^ m) →
      O.valuation (aeval x g') = O.valuation (x l₀ ^ m') → O.valuation (aeval x (g * g')) = O.valuation (x l₀ ^ (m + m')) :=
    fun e e' => by rw [map_mul, map_mul, e, e', pow_add, map_mul]
  let B : Subalgebra K R :=
    { carrier := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧
        O.valuation (aeval x g) = O.valuation (x l₀ ^ m) ∧ a = aeval x f / aeval x g}
      mul_mem' := by
        rintro _ _ ⟨f, g, m, a, b, e, rfl⟩ ⟨f', g', m', a', b', e', rfl⟩
        exact ⟨f * f', g * g', m + m', a.mul a', b.mul b', hValMul e e', by rw [map_mul, map_mul, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨f, g, m, a, b, e, rfl⟩ ⟨f', g', m', a', b', e', rfl⟩
        exact ⟨f * g' + g * f', g * g', m + m', (a.mul b').add (b.mul a'), b.mul b', hValMul e e', by
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hNeZero e) (hNeZero e')]⟩
      algebraMap_mem' := fun c => ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩ }
  refine ⟨B, fun _ => Iff.rfl, ?_, fun l e => ⟨fun j => ⟨X j, X l, 1, isHomogeneous_X _ _, isHomogeneous_X _ _,
    by simpa using e, by simp⟩, ?_⟩⟩
  · rintro _ ⟨f, g, m, a, b, e, rfl⟩
    refine ⟨(div_mem_iff_valuation_le3 (hNeZero e)).2 (e ▸ (div_mem_iff_valuation_le3 (pow_ne_zero _ n0)).1 (aeval_div_pow_mem { O.toSubring with algebraMap_mem' := o } a
      fun j => (div_mem_iff_valuation_le3 n0).2 (hMaxVal2 j))), fun u => ⟨g, f, m, b, a, ((valuation_div_eq_one_iff (hNeZero e)).1 u).trans e, inv_div _ _⟩⟩
  · rintro B' d k _ ⟨f, g, m, a, b, e', rfl⟩
    have n : x l ^ m ≠ 0 := pow_ne_zero _ (hNeZero (m := 1) (by rwa [pow_one]))
    rw [← div_div_div_cancel_right₀ n, div_eq_mul_inv]
    exact B'.mul_mem (aeval_div_pow_mem B' a k) (d _ (aeval_div_pow_mem B' b k) ((valuation_div_eq_one_iff n).2 (by rw [e', map_pow, map_pow, e])))

end ProjectiveVarieties2.G.halfSupportIntegral
