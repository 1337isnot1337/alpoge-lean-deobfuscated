/- Reading edition
Uses a prime existence hypothesis and an extension containing a primitive twelfth root to
find a bounded prime congruent to one modulo twelve avoiding four elements when p exceeds
the bound.
-/

module
public import P.Consequences.H.HeightBoundForRationalPrimeSupportPart2
public import P.Consequences.E.ExtendedDegreeDiscriminantBoundPart2
public import P.Consequences.T.TwelfthCyclotomicDiscriminantBoundsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma ideal_eq_top_of_coprime_mem {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma sum_union_le_of_nonneg {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma log_sum_le_seventy_two_mul_degree {d : ℝ} (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have hLogTwoNonneg4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma card_quotient_comap_of_prime_card {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (hIndexJ : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) hIndexJ
  · exact h1

private lemma twelve_dvd_card_sub_one_of_roots {F : Type*} [Field F] [Fintype F] (ω : F)
    (h6 : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * h6
  have hOmegaNeZero : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have hNotDvdSix : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h6 - e)
  have hNotDvdFour : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have hOrderTwelve : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← hOrderTwelve]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω hOmegaNeZero)

private lemma small_prime_of_cyclotomic_extension (hSmallSplit : SmallSplitPrimeOutsideSet) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (hDegreeLe20 : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, projectiveVanishingOrder q (x k) = 0 := by
  classical
  choose S hSp hExists40 hSpec100 using fun k => exists_prime_support_log_sum_le (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have hTPrime : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have hTwoMem : 2 ∈ T := by simp [hT]
  have hThreeMem : 3 ∈ T := by simp [hT]
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have hFinrankRealLe : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have hLogNonneg : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have hSumLogLe : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have hSumTwoThree : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_le_of_nonneg (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) hLogNonneg
    have hu1 := sum_union_le_of_nonneg (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) hLogNonneg
    have hu2 := sum_union_le_of_nonneg (A := S 0 ∪ S 1) (B := S 2) hLogNonneg
    have hu3 := sum_union_le_of_nonneg (A := S 0) (B := S 1) hLogNonneg
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_sum_le_seventy_two_mul_degree hFinrankOne
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := hSpec100 0
    have h1 := hSpec100 1
    have h2 := hSpec100 2
    have h3 := hSpec100 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, hlNotMem, hlb, Q, hQMaximal, hlMemQ, hQNorm⟩ :=
    hSmallSplit K' T (8 * finrank ℚ K' * (h + 9)) hTPrime hS0 hSumLogLe
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hDiscrBound : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := aux_bound_of_degree_discr_growth (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos hDegreeLe20 hDiscrBound hh
  rw [hcast K] at hB
  have hlBound : (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have hLogTwoNonneg4 : l ≠ 2 := fun e => hlNotMem (e ▸ hTwoMem)
  have hlNeThree : l ≠ 3 := fun e => hlNotMem (e ▸ hThreeMem)
  have hFiveLe : 5 ≤ l := by
    by_contra hlt
    have hTwoLe := hl.two_le
    interval_cases l
    · exact hLogTwoNonneg4 rfl
    · exact hlNeThree rfl
    · exact absurd hl (by norm_num)
  by_cases hlSmall : l = p
  · left
    rw [← hlSmall]
    exact hlBound
  right
  have hQNeTop : Q ≠ ⊤ := hQMaximal.ne_top
  have hQCard : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← hQNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (hQCard ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have hFintypeCard : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, hQCard]
  have hPrimeNeZero : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine hQNeTop (ideal_eq_top_of_coprime_mem ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) hlMemQ ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have hZetaSix : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have hZetaCycloThree : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have hOmegaSix : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) hZetaSix
    simpa [hω] using this
  have hOmegaCycloThree : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) hZetaCycloThree
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using hPrimeNeZero 2 Nat.prime_two (Ne.symm hLogTwoNonneg4)
  have hThreeNe : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using hPrimeNeZero 3 Nat.prime_three (Ne.symm hlNeThree)
  have h12 := twelve_dvd_card_sub_one_of_roots ω hOmegaSix hOmegaCycloThree f2 hThreeNe
  rw [hFintypeCard] at h12
  have hlModTwelve : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact hlMemQ
  have hComapNeBot : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, hComapNeBot⟩
  have hqNorm : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact card_quotient_comap_of_prime_card f Q hl hQCard (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, hFiveLe, hlSmall, hlModTwelve, hlBound, hqNorm, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', hlPrimeMem, hlPrimeSpec⟩ := hExists40 k q hk
  have hlPrimeMemT := hsub k hlPrimeMem
  have hPrimeMemQ : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 hlPrimeSpec
    rwa [map_natCast] at this
  exact hQNeTop (ideal_eq_top_of_coprime_mem
    ((Nat.coprime_primes hl (hTPrime l' hlPrimeMemT)).2 (fun e => hlNotMem (e ▸ hlPrimeMemT))) hlMemQ hPrimeMemQ)

theorem small_prime_avoiding_four_elements (hSmallSplit : SmallSplitPrimeOutsideSet) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, projectiveVanishingOrder q (x k) = 0 :=
  small_prime_of_cyclotomic_extension hSmallSplit (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) cyclotomic_twelve_degree_discr_bounds.1
    cyclotomic_twelve_degree_discr_bounds.2 x hx h hh hsum p

end ArithmeticResults
