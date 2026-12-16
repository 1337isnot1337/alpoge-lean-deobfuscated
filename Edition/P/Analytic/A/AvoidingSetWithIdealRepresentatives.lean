/- Reading edition
P.M27748 · How can we enlarge a prime set to generate the class group while avoiding forbidden ideals?

In project-zeros, let m : Ideal (𝓞 K) with m ≠ ⊥, let n : ℕ with n ≠ 0, and let
ideals : Finset (Ideal (𝓞 K)) be a finite set of ideals (not assumed prime, maximal, or nonzero)
such that every q ∈ ideals satisfies (n : 𝓞 K) ∉ q and ¬ m ≤ q (hIdealConditions). The sole
theorem exists_avoiding_set_with_ideal_reps (w463393, source lines 17–89) constructs a finite set
S : Finset (Ideal (𝓞 K)) such that: (i) every p ∈ S is maximal, (ii) every maximal p with m ≤ p
lies in S, (iii) every maximal p with (n : 𝓞 K) ∈ p lies in S, (iv) q ∉ S for every q ∈ ideals,
and (v) HasSupportedIdealRepresentatives K (· ∈ S) (P.M51919, line 39).

1. Build the avoidance modulus (source lines 24–39). Set m0 := m · Ideal.span {(n : 𝓞 K)}, which
   is nonzero because m ≠ ⊥ and n ≠ 0 in the characteristic-zero ring 𝓞 K. Drop ⊥ by setting
   nonzeroIdeals := ideals.filter (· ≠ ⊥), and define m' := m0 · ∏ q ∈ nonzeroIdeals, q; this is
   nonzero as a product of nonzero ideals (including the empty-product case ⊤).
2. Choose class-group generators away from m' (source line 40). Apply P.M78090's
   exists_unramified_primes_avoiding_modulus (w321975, line 98) with M := K to obtain
   T : Finset (Ideal (𝓞 K)) of maximal ideals with ¬ m' ≤ p and
   HasSupportedIdealRepresentatives K (· ∈ T).
3. Adjoin prime divisors of m0 (source lines 41–68). Show p ∈ normalizedFactors m0 iff p is
   maximal and m0 ≤ p (lines 42–57, using associated_iff_eq on ideals), and put
   S := T ∪ (normalizedFactors m0).toFinset (line 58). Every element of S is maximal (lines
   59–62), and every maximal ideal containing m or (n) contains m0 and thus lies in S (lines
   63–68).
4. Disjointness from ideals and class representatives (source lines 69–89). Take q ∈ ideals. If
   q ∈ T, then q is maximal, so q ≠ ⊥ (since 𝓞 K is not a field), giving q ∈ nonzeroIdeals and
   m' ≤ q, contradicting ¬ m' ≤ q (lines 71–81). If q ∈ (normalizedFactors m0).toFinset, then q is
   maximal (hence prime) and m · (n) ≤ q, forcing m ≤ q or (n) ≤ q, contradicting hIdealConditions
   (lines 82–86). Since T ⊆ S, every supported ideal representative in T also works in S (lines
   87–89).

Sanity check: for K = ℚ, m = (6), n = 2, and ideals = {(5), (14), ⊥} (note (14) is composite and
⊥ is allowed, and 2 ∉ (14), ¬ (6) ≤ (14) since ideal containment is reverse divisibility), we get
m0 = (12), nonzeroIdeals = {(5), (14)}, m' = (840), and (normalizedFactors (12)).toFinset =
{(2), (3)}. Adding any T of maximal ideals not dividing 840 yields S = T ∪ {(2), (3)}, which
contains (2) and (3), excludes (5), (14), and ⊥, and generates the (trivial) class group of ℚ.

Used by P.M16968.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.C.CoprimeIdealClassRepresentativesPart2

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_avoiding_set_with_ideal_reps (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (n : ℕ) (hn : n ≠ 0) (ideals : Finset (Ideal (𝓞 K)))
    (hIdealConditions : ∀ q ∈ ideals, (n : 𝓞 K) ∉ q ∧ ¬ m ≤ q) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ p ∈ S, p.IsMaximal) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) ∧ (∀ q ∈ ideals, q ∉ S) ∧
      RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S) := by
  classical
  set m0 : Ideal (𝓞 K) := m * Ideal.span {(n : 𝓞 K)} with hm0Def
  have hSpanNeBot : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hm0 : m0 ≠ ⊥ := by
    rw [hm0Def, Ne, Ideal.mul_eq_bot]
    push Not
    exact ⟨hm, hSpanNeBot⟩
  set nonzeroIdeals := ideals.filter (· ≠ ⊥) with hNonzeroIdeals
  set m' : Ideal (𝓞 K) := m0 * ∏ q ∈ nonzeroIdeals, q with hmPrimeDef
  have hm' : m' ≠ ⊥ := by
    have hProdNeZero : (∏ q ∈ nonzeroIdeals, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    exact mul_ne_zero (show m0 ≠ 0 from hm0) hProdNeZero
  obtain ⟨T, hT, -, hTReps⟩ := RayNormReciprocity.NormIndex.exists_unramified_primes_avoiding_modulus (M := K) m' hm'
  have hM0Ne : m0 ≠ 0 := hm0
  have hA : ∀ p : Ideal (𝓞 K), p.IsMaximal → m0 ≤ p →
      p ∈ UniqueFactorizationMonoid.normalizedFactors m0 := by
    intro p hp hle
    have hp0 : p ≠ ⊥ := by
      rintro rfl
      exact hm0 (le_bot_iff.mp hle)
    have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hM0Ne
      hpr.irreducible (Ideal.dvd_iff_le.mpr hle)
    rwa [associated_iff_eq.mp hpq]
  have hB : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors m0, q.IsMaximal ∧ m0 ≤ q := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have hqNotBot : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
    refine ⟨(Ideal.isPrime_of_prime hqp).isMaximal hqNotBot, ?_⟩
    exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  refine ⟨T ∪ (UniqueFactorizationMonoid.normalizedFactors m0).toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · exact (hB p (Multiset.mem_toFinset.mp h)).1
  · intro p hp hle
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_left hle)))
  · intro p hp hn'
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_right ?_)))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hn'
  · intro q hq hMemUnion
    rcases Finset.mem_union.mp hMemUnion with h | h
    · have hmax := (hT q h).1
      have hnle := (hT q h).2.1
      have hqNotBot : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax
        (NumberField.RingOfIntegers.not_isField K)
      apply hnle
      refine le_trans Ideal.mul_le_right ?_
      apply Ideal.le_of_dvd
      have hmem : q ∈ nonzeroIdeals := by
        rw [hNonzeroIdeals, Finset.mem_filter]
        exact ⟨hq, hqNotBot⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · obtain ⟨hmax, hle⟩ := hB q (Multiset.mem_toFinset.mp h)
      rcases hmax.isPrime.mul_le.mp hle with h1 | h1
      · exact (hIdealConditions q hq).2 h1
      · apply (hIdealConditions q hq).1
        exact h1 (Ideal.subset_span (Set.mem_singleton _))
  · intro I hI
    obtain ⟨J, a, b, ha, hb, hJNeBot, heq, hsupp⟩ := hTReps I hI
    exact ⟨J, a, b, ha, hb, hJNeBot, heq, fun Q hQ hJLeQ => Finset.mem_union_left _ (hsupp Q hQ hJLeQ)⟩

end

end Deduction2.ZetaDivisibility.CoverStatement
