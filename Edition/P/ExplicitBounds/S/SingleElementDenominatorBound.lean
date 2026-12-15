/- Reading edition
Finds a positive integer clearing a number field element’s denominator and bounds its
logarithm and each archimedean logarithmic size by the field degree times the height.
-/

import P.ExplicitBounds.L.LogHouseAndIdealBounds
import P.ExplicitBounds.F.FractionHeightByIdealNorms

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open NumberField Module _root_.StatementData

theorem exists_denominator_and_place_bounds {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * ht x := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  replace hx : (a : K) / b = x := hx
  subst hx
  have hBNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨B, hB⟩ : Ideal.span {a, b} ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (by simp)))
  have hnorm : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B = (Algebra.norm ℤ b).natAbs := by
    rw [← map_mul, ← hB, Ideal.absNorm_span_singleton]
  have hNormProdNeZero : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B ≠ 0 := by
    rw [hnorm, Int.natAbs_ne_zero]; exact Algebra.norm_ne_zero_iff.mpr hBNeZero
  obtain ⟨hI0, hB0⟩ := mul_ne_zero_iff.mp hNormProdNeZero
  have hLogNormSplit : ArithBounds.NumberFieldReduction2.logNorm2 b =
      Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [ArithBounds.NumberFieldReduction2.logNorm2, ← Int.cast_abs, ← Nat.cast_natAbs, ← hnorm, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
  have hRatioHeight := ArithBounds.NumberFieldReduction2.fraction_height_identity K a b hBNeZero
  have hWeightedLogNonneg : ∀ w : InfinitePlace K, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
    fun w => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => hWeightedLogNonneg w
  have hLogNormBNonneg := Real.log_natCast_nonneg (Ideal.absNorm B)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, ?_, fun w => ?_⟩
  ·
    have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have hCastBNeZero : (b : K) ≠ 0 := by exact_mod_cast hBNeZero
    have e : (y : K) * b = Ideal.absNorm B * a := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hy
    rw [mul_div_assoc', eq_div_iff hCastBNeZero, e]
  · linarith
  · calc Real.log (max 1 (w ((a : K) / b)))
        ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
          le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
          Finset.single_le_sum (fun v _ => hWeightedLogNonneg v) (Finset.mem_univ w)
      _ ≤ _ := by linarith

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
