/- Reading edition
Bounds sums of logarithms of primes by the log of a natural number or by degree times the
log denominator radical, using ideal norms of prime ideals and vanishing order criteria.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem log_naturalRadical_eq_sum (n : ℕ) : log (abcRadical n) = ∑ l ∈ n.primeFactors, log l := by
  rw [abcRadical, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hl).ne_zero]

theorem sum_log_primes_le_log {m : ℕ} (hm : m ≠ 0) (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ l ∣ m) :
    ∑ l ∈ P, log l ≤ log m := by
  have hdvd : ∏ l ∈ P, l ∣ m :=
    Finset.prod_primes_dvd m (fun l hl => (hP l hl).1.prime) fun l hl => (hP l hl).2
  rw [← Real.log_prod fun l hl => Nat.cast_ne_zero.2 (hP l hl).1.ne_zero, ← Nat.cast_prod]
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast Finset.prod_pos fun l hl => (hP l hl).1.pos
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

variable {F : Type} [Field F] [NumberField F]

private lemma log_abs_norm_nonneg4 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem logDenominatorRadical_nonneg (x : F) : 0 ≤ logDenominatorRadical x := by
  unfold logDenominatorRadical
  exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => log_abs_norm_nonneg4 v)
    (Nat.cast_nonneg _)

private lemma absNorm_span_natCast3 (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) = n ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma absNorm_eq_prime_pow {v : HeightOneSpectrum (𝓞 F)} {l : ℕ} (hl : l.Prime)
    (hlv : (l : 𝓞 F) ∈ v.asIdeal) : ∃ k, 0 < k ∧ Ideal.absNorm v.asIdeal = l ^ k := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ l ^ finrank ℚ F := by
    rw [← absNorm_span_natCast3]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hlv)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).mp hdvd
  refine ⟨k, Nat.pos_of_ne_zero fun hk0 => ?_, hk⟩
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, hk0, pow_zero] at h1
  exact lt_irrefl _ h1

theorem sum_log_primes_le_radical (x : F) (P : Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime ∧ ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F x) :
    ∑ l ∈ P, log l ≤ finrank ℚ F * logDenominatorRadical x := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · simpa using mul_nonneg (Nat.cast_nonneg (finrank ℚ F)) (logDenominatorRadical_nonneg x)
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hP l₀ hl₀).2.choose⟩
  choose! V hPrimePowerNorm hSubset28 using fun l hl => (hP l hl).2
  have hfin := HeightOneSpectrum.Support.finite (R := 𝓞 F) x
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hHeightSum : (finrank ℚ F : ℝ) * logDenominatorRadical x =
      ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [logDenominatorRadical, mul_div_cancel₀ _ hd]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [hHeightSum]
  have hinj : Set.InjOn V P := by
    intro l hl l' hl' h
    obtain ⟨k, hk, hkv⟩ := absNorm_eq_prime_pow (hP l hl).1 (hPrimePowerNorm l hl)
    obtain ⟨k', -, hNormPow2⟩ := absNorm_eq_prime_pow (hP l' hl').1 (hPrimePowerNorm l' hl')
    rw [h, hNormPow2] at hkv
    have hdvd : l ∣ l' ^ k' := hkv ▸ dvd_pow_self l hk.ne'
    exact (Nat.prime_dvd_prime_iff_eq (hP l hl).1 (hP l' hl').1).mp
      ((hP l hl).1.dvd_of_dvd_pow hdvd)
  calc ∑ l ∈ P, log (l : ℝ) ≤ ∑ l ∈ P, log (Ideal.absNorm (V l).asIdeal : ℝ) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨k, hk, hkv⟩ := absNorm_eq_prime_pow (hP l hl).1 (hPrimePowerNorm l hl)
        refine Real.log_le_log (by exact_mod_cast (hP l hl).1.pos) ?_
        rw [hkv]
        exact_mod_cast Nat.le_self_pow hk.ne' l
    _ = ∑ v ∈ P.image V, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ =>
          log_abs_norm_nonneg4 v
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
        exact hfin.mem_toFinset.2 (hSubset28 l hl)

private lemma order_nonneg_iff_valuation_le_one {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    (y : L) : 0 ≤ projectiveVanishingOrder w y ↔ w.valuation L y ≤ 1 := by
  unfold projectiveVanishingOrder
  by_cases hy : w.valuation L y = 0
  · simp [hy]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hy, WithZero.exp_zero]

theorem order_nonneg_of_integral_at_prime {L : Type} [Field L] [NumberField L] (a : F →+* L) {x : F}
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hw : w.valuation L (l : L) < 1)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F x ≤ 1) :
    0 ≤ projectiveVanishingOrder w (a x) := by
  let _ : Algebra F L := a.toAlgebra
  let v : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := Ideal.under (𝓞 F) w.asIdeal
      isPrime := inferInstance
      ne_bot := Ideal.under_ne_bot (𝓞 F) w.ne_bot }
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hlMem : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    exact_mod_cast hw
  have hlv : (l : 𝓞 F) ∈ v.asIdeal := by
    show (l : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
    rw [Ideal.mem_comap, map_natCast]
    exact hlMem
  rw [order_nonneg_iff_valuation_le_one, show a x = algebraMap F L x from rfl,
    ← HeightOneSpectrum.valuation_liesOver L v w x]
  exact pow_le_one' (h v hlv) _

end ArithmeticResults.DegreeTheory
