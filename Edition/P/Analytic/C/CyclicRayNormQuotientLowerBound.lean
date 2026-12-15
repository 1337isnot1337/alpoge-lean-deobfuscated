/- Reading edition
Establishes that the ray norm quotient has cardinality at least the cyclic extension
degree for every nonzero modulus divisible by a suitable modulus supported on ramified
primes.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.R.RayNormIndexAssemblyBound
import P.Analytic.C.CyclicRayNormRelIndexBound
import P.Analytic.C.CyclicLocalNormIndexLowerBound
import P.Analytic.C.CoprimeIdealClassRepresentativesPart2
import P.Analytic.R.RamifiedPrimesFiniteness

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

private lemma maximal_ideal_ne_bot (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma exponent_le_multiplicity_of_le_pow (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ NormIndex.primeMultiplicity K m p := by
  have hp0 : p ≠ ⊥ := maximal_ideal_ne_bot K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have hCountLe := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at hCountLe
  exact hCountLe

theorem cyclic_ray_norm_lower_bound : cyclicRayNormLowerBound := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := NormIndex.exists_finset_ramified_primes (K := K) (M := M)
  have hEventuallyFinrankBound : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / NormIndex.primesAboveCount K M p ≤ NormIndex.localUnitNormIndex K M p k :=
    fun p hp => (NormIndex.localIndex_ge_degree_div_primesAbove hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using hEventuallyFinrankBound
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have hM0NeBot : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact maximal_ideal_ne_bot K p ((hR p).1 hp).1)
  have hM0LeIff : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ isRamifiedPrime K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have hQMaximal : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := hQMaximal.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro hUnramified2
      have hPMemR : p ∈ R := (hR p).2 ⟨hp, hUnramified2⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hPMemR)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, hM0NeBot, hM0LeIff, fun m hm hle => ?_⟩
  obtain ⟨T, hT, hLiftEq4, hLiftSpec3⟩ := NormIndex.exists_unramified_primes_avoiding_modulus (M := M) m hm
  set S := T ∪ NormIndex.primeSupport K m with hS4
  have hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → m ≤ p :=
    fun p hp hr => hle.trans ((hM0LeIff p hp).2 hr)
  have G := NormIndex.prod_localIndex_le_rayNormCard_mul_relIndex m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) hUnramified2 hLiftEq4
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have hSetCondition : NormIndex.HasSupportedIdealRepresentatives K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hWitnessRelation, heq, hsupp⟩ := hLiftSpec3 I hI
    exact ⟨J, a, b, ha, hb, hWitnessRelation, heq, fun Q hQ hQMem => Finset.mem_union_left _ (hsupp Q hQ hQMem)⟩
  have hMemS2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ NormIndex.primeMultiplicity K m p := exponent_le_multiplicity_of_le_pow K m p hm hp 1 (by rw [pow_one]; exact hUnramified2 p hp hr)
    unfold NormIndex.primeSupport
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := NormIndex.finrank_mul_relIndex_le hcyc S hS hSetCondition hMemS2 (NormIndex.primeMultiplicity K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, NormIndex.localUnitNormIndex K M p (NormIndex.primeMultiplicity K m p) with hΛ
  set X := ∏ p ∈ S, n / NormIndex.primesAboveCount K M p with hX
  set I := (NormIndex.rayNormSubgroup K M S (NormIndex.primeMultiplicity K m)).relIndex (NormIndex.sUnitSubgroup K S) with hI
  set h := rayNormQuotientCard K M m with hh
  set r := (complexifiedRealPlaces K M).card with hr
  have hXLeLambda : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : isRamifiedPrime K M p
    · have hPMemR : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p hPMemR
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ NormIndex.primeMultiplicity K m p := by
        apply exponent_le_multiplicity_of_le_pow K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hPMemR))
      exact h1.trans h2
    · exact (NormIndex.localIndex_ge_degree_div_primesAbove hcyc p (hS p hp)).2 hpr _
  have hXPos : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := NormIndex.primesAboveCount_bounds (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have hTwoPowPos : 0 < 2 ^ r := pow_pos (by norm_num) _
  have hIPos : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le hXPos hXLeLambda) hTwoPowPos
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ hXLeLambda
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key hIPos

end RayNormReciprocity

end Deduction2
