/- Reading edition
Uses the product formula and finiteness of exceptional places to show the place dependent
correction factors equal one almost everywhere and compute their logarithmic sum through
heights.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace FinitePlaceLogSumFormula

variable {F : Type} [Field F] [NumberField F]

lemma sum_log_finitePlace_eq_neg_infinite {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma finite_places_ne_one3 {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma finite_places_gt_one (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (hWitness : 1 < v a) => ?_
    rw [ha, map_zero] at hWitness
    exact absurd hWitness (by norm_num)
  · exact (finite_places_ne_one3 ha).subset fun v hWitness => ne_of_gt hWitness

lemma log_place_correction_eq {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hValRNe : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div hValRNe hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hValRNe (pow_ne_zero _ hva)) hvb,
      Real.log_mul hValRNe (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma finite_pairs {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((finite_places_ne_one3 hR').union (finite_places_ne_one3 hb)).union (finite_places_gt_one a)).subset ?_
  intro v hWitness
  simp only [Set.mem_ofPred_eq] at hWitness
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply hWitness
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end FinitePlaceLogSumFormula

theorem finite_correction_sum_holds : FinitePlaceLogSumFormula := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨FinitePlaceLogSumFormula.finite_pairs hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hSupportFinite : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (FinitePlaceLogSumFormula.finite_places_ne_one3 hR').subset fun v hWitness h1 => hWitness (by simp [h1])
  have hSupportFiniteB : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (FinitePlaceLogSumFormula.finite_places_ne_one3 hb).subset fun v hWitness h1 => hWitness (by simp [h1])
  have hSupportFiniteA : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (FinitePlaceLogSumFormula.finite_places_gt_one a).subset fun v hWitness => ?_
    simp only [Function.mem_support] at hWitness
    by_contra h
    apply hWitness
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [FinitePlaceLogSumFormula.log_place_correction_eq hb hR]
  rw [finsum_sub_distrib (hSupportFinite.union hSupportFiniteA |>.subset (Function.support_add _ _)) hSupportFiniteB,
    finsum_add_distrib hSupportFinite hSupportFiniteA, ← mul_finsum, FinitePlaceLogSumFormula.sum_log_finitePlace_eq_neg_infinite hR', FinitePlaceLogSumFormula.sum_log_finitePlace_eq_neg_infinite hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end ArithmeticCore.MilnorWood2.Algebra3
