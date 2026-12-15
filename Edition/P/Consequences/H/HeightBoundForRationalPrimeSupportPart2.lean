/- Reading edition
Covers all nonzero orders of a number field element by rational primes whose logarithms
sum to at most twice the field degree times its height.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma exists_prime_below_log_le_log_norm {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 :=
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod, ← Multiset.prod_coe,
    v.isPrime.multiset_prod_mem_iff_exists_mem] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
  refine ⟨q, Nat.prime_of_mem_primeFactorsList hq, hav, ?_⟩
  exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactorsList hq))

theorem exists_prime_support_log_sum_le {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), projectiveVanishingOrder v x ≠ 0 → ∃ l ∈ S, (l : 𝓞 K) ∈ v.asIdeal) ∧
      ∑ l ∈ S, Real.log l ≤ 2 * finrank ℚ K * ht x := by
  classical
  choose p hp hPrimeBelowLog hValuationLe4 using exists_prime_below_log_le_log_norm (K := K)
  refine ⟨(valuationSupport x).image p, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact hp v
  · intro v hWitness
    refine ⟨p v, Finset.mem_image_of_mem _ ((mem_valuationSupport_iff hx).mpr fun h1 ↦ hWitness ?_), hPrimeBelowLog v⟩
    simp [projectiveVanishingOrder, h1]
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    calc ∑ l ∈ (valuationSupport x).image p, Real.log l
        ≤ ∑ v ∈ valuationSupport x, Real.log (p v) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
      _ ≤ ∑ v ∈ valuationSupport x, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hValuationLe4 v
      _ = finrank ℚ K * normalizedLogNormSum (valuationSupport x) := by
          rw [normalizedLogNormSum, mul_div_cancel₀ _ hd.ne']
      _ ≤ finrank ℚ K * (2 * ht x) :=
          mul_le_mul_of_nonneg_left (support_log_norm_le_twice_ht x) hd.le
      _ = 2 * finrank ℚ K * ht x := by ring

end ArithmeticResults
