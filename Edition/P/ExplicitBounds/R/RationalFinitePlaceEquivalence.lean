/- Reading edition
Identifies finite places of ℚ with primes by computing ideal norms and showing that each
absolute value equals the corresponding p-adic norm.
-/

import P.ExplicitBounds.D.DerivationAndRationalPlaceStatements

section

noncomputable section
namespace ArithBounds.RationalHeights.ArithmeticFoundations
open NumberField

private lemma as_ideal_eq_span_nat_generator (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [Ideal.mem_span_singleton,
    ← Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]

private lemma absNorm_eq_natGenerator2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [as_ideal_eq_span_nat_generator, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
      pow_one]

private lemma finite_place_natGenerator (w : FinitePlace ℚ) :
    w (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℝ)⁻¹ := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal
  have hNonzero : ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : 𝓞 ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 hp.ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding_int, IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hNonzero
    (as_ideal_eq_span_nat_generator _), WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [absNorm_eq_natGenerator2, WithZero.toAdd_unzero_eq_log]

private lemma finite_place_other_prime (w : FinitePlace ℚ) {q : ℕ} (hq : q.Prime)
    (hNonzero : q ≠ Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) : w (q : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_eq_one_iff_notMem, as_ideal_eq_span_nat_generator, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact hNonzero ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hq).1 h').symm

private lemma finite_place_nat_eq_padicNorm (w : FinitePlace ℚ) (n : ℕ) :
    w (n : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) n : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    have hq' : q.Prime := hq
    by_cases h : q = Rat.HeightOneSpectrum.natGenerator w.maximalIdeal
    · rw [h, finite_place_natGenerator, padicNorm.padicNorm_p_of_prime]
      push_cast
      rfl
    · have := Fact.mk hq'
      rw [finite_place_other_prime w hq' h, padicNorm.padicNorm_of_prime_of_ne (Ne.symm h)]
      simp
  | mul a b ha hb => simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]

private lemma finite_place_eq_padic_norm (w : FinitePlace ℚ) (x : ℚ) :
    w x = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) x : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  have hint (m : ℤ) : w (m : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) m :
      ℝ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using finite_place_nat_eq_padicNorm w n
    · simpa only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg] using
          finite_place_nat_eq_padicNorm w n
  rw [← Rat.num_div_den x, map_div₀, padicNorm.div, Rat.cast_div, hint, finite_place_nat_eq_padicNorm]

theorem rational_finite_place_equivalence : RationalFinitePlaceEquivalence :=
  ⟨FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv,
    fun w => ⟨absNorm_eq_natGenerator2 w.maximalIdeal, fun x => finite_place_eq_padic_norm w x⟩⟩

end ArithBounds.RationalHeights.ArithmeticFoundations
