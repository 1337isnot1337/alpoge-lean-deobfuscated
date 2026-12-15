/- Reading edition
Bounds the conductor size below using the discriminant and controls its increase when
adjoining all prime ideals dividing positive integers up to a cutoff.
-/

module
public import P.Arithmetic.E.EffectivePlaneModelHeightStatement

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain Module

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_abs_norm_le_finrank_mul_log4 {N : ℕ} (hN : 0 < N) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ l ∈ T, (N : 𝓞 F) ∈ l.asIdeal) :
    ∑ l ∈ T, Real.log (Ideal.absNorm l.asIdeal) ≤ finrank ℚ F * Real.log N := by
  have hdvd : (∏ l ∈ T, l.asIdeal) ∣ Ideal.span {(N : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun l _ m _ hlm => ?_) fun l hl => ?_
    · exact Ideal.isCoprime_of_isMaximal fun h => hlm (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hT l hl))
  have hle : ∏ l ∈ T, Ideal.absNorm l.asIdeal ≤ N ^ finrank ℚ F := by
    rw [← map_prod, ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) (map_dvd _ hdvd)
  have hNonzero : ∀ l ∈ T, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  rw [← Real.log_prod hNonzero, ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos fun l hl => lt_of_le_of_ne (by positivity) (hNonzero l hl).symm)
  exact_mod_cast hle

private lemma normalized_sum_log_abs_norm_nonneg (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma log_abs_discr_nonneg40 : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem one_le_conductor_size (S : Finset (HeightOneSpectrum (𝓞 F))) : 1 ≤ conductorSize2 F S := by
  have := normalized_sum_log_abs_norm_nonneg S
  have := log_abs_discr_nonneg40 (F := F)
  unfold conductorSize2
  linarith

theorem one_add_log_discr_le_conductor_size (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 + Real.log |(discr F : ℝ)| ≤ conductorSize2 F S := by
  have := normalized_sum_log_abs_norm_nonneg S
  unfold conductorSize2
  linarith

theorem exists_enlargement_avoiding_small_ints (c : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ S' ∧
      (∀ l ∉ S', ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 F) ∉ l.asIdeal) ∧
      conductorSize2 F S' ≤ (1 + Real.log c.factorial) * conductorSize2 F S := by
  classical
  have hNonzero : Ideal.span {((c.factorial : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast c.factorial_ne_zero
  set T := (Ideal.finite_factors hNonzero).toFinset
  have hT : ∀ l ∈ T, ((c.factorial : ℕ) : 𝓞 F) ∈ l.asIdeal := fun l hl => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hl
    exact hl
  refine ⟨S ∪ T, Finset.subset_union_left, fun l hl i hi hic hiMem => hl ?_, ?_⟩
  · refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ?_)
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hi hic
    rw [hk, Nat.cast_mul]
    exact l.asIdeal.mul_mem_right _ hiMem
  have hsum := sum_log_abs_norm_le_finrank_mul_log4 (F := F) c.factorial_pos T hT
  have hSumUnion := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun l => Real.log (Ideal.absNorm l.asIdeal))
  have hint : 0 ≤ ∑ l ∈ S ∩ T, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hST : (∑ l ∈ S ∪ T, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F ≤
      (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log c.factorial := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  have h1 := one_le_conductor_size S
  have hc : 0 ≤ Real.log c.factorial := Real.log_natCast_nonneg _
  unfold conductorSize2 at h1 ⊢
  nlinarith

end ArithmeticCore.FrobeniusProjectiveFiltration
