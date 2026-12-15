/- Reading edition
Relates exceptional finite places of a nonzero integer to prime ideal divisors and bounds
their prime sum using the principal ideal norm.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace prime_sum_bound_for_integer

theorem place_ne_one_iff_dvd_span {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≠ 1 ↔ w.maximalIdeal.asIdeal ∣ Ideal.span {x} := by
  have hle : w (x : F) ≤ 1 := FinitePlace.norm_embedding_eq w x ▸
    FinitePlace.norm_le_one F w.maximalIdeal x
  rw [ne_iff_lt_iff_le.mpr hle, ← FinitePlace.norm_embedding_eq w, Ideal.dvd_span_singleton]
  exact FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal x

theorem abs_norm_span_int_cast {F : Type} [Field F] [NumberField F] (n : ℤ) :
    (Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) : ℝ) = |(n : ℝ)| ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_intCast (algebraMap ℤ (𝓞 F)),
    Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs]
  simp

end prime_sum_bound_for_integer

theorem prime_sum_bound_for_integer : PrimeSumBoundForInteger := by
  intro F _ _ n hn
  have hx : (n : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace F ↦ w ((n : 𝓞 F) : F)).Finite :=
    FinitePlace.hasFiniteMulSupport_int hx
  have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
  have hmem : ∀ w,
      w ∈ hfin.toFinset ↔ w.maximalIdeal.asIdeal ∣ Ideal.span {(n : 𝓞 F)} := by
    intro w
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, prime_sum_bound_for_integer.place_ne_one_iff_dvd_span]
  have hNonzero : ∀ w : FinitePlace F, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
    intro w
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact w.maximalIdeal.ne_bot
  have hsum : primeSum2 (hfin.toFinset : Set (FinitePlace F)) =
      Real.log (Ideal.absNorm (∏ w ∈ hfin.toFinset, w.maximalIdeal.asIdeal)) := by
    rw [primeSum2, finsum_mem_coe_finset, map_prod, Nat.cast_prod, Real.log_prod]
    exact fun w _ ↦ hNonzero w
  have hdvd : ∏ w ∈ hfin.toFinset, w.maximalIdeal.asIdeal ∣ Ideal.span {(n : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hvw
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne v.maximalIdeal.isMaximal w.maximalIdeal.isMaximal
        fun h ↦ hvw (FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.ext h))
    · exact fun w hw ↦ (hmem w).mp hw
  have hNormNeZero : Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hNormNeZero) (map_dvd Ideal.absNorm hdvd)
  have hpos : 0 < Ideal.absNorm (∏ w ∈ hfin.toFinset, w.maximalIdeal.asIdeal) :=
    Nat.pos_of_dvd_of_pos (map_dvd Ideal.absNorm hdvd) (Nat.pos_of_ne_zero hNormNeZero)
  refine ⟨hfin.toFinset, fun w hw ↦ ?_, ?_, ?_⟩
  · by_contra h
    rw [← hcast] at h
    exact hw (hfin.mem_toFinset.mpr h)
  · rw [hsum]
    exact Real.log_natCast_nonneg _
  · rw [hsum, ← Real.log_pow, ← prime_sum_bound_for_integer.abs_norm_span_int_cast]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

end ArithmeticCore.MilnorWood2.Algebra3
