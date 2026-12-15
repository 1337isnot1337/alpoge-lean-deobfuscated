/- Reading edition
Shows that an S-unit lying in n-th powers times deep congruence subgroups at all primes of
S is a global n-th power, under hypotheses on S and roots of unity.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.E.ExistenceOfKummerExtensions
import P.Analytic.S.SingleGeneratorKummerIsCyclic
import P.Analytic.K.KummerUnramifiedAtCoprimePrimes
import P.Analytic.K.KummerPrimeSplitsCompletely
import P.Analytic.P.PrimitiveRootForcesComplexPlaces
import P.Analytic.U.UnramifiedCyclicSplittingExtensionIsTrivial

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem sUnit_inf_congruence_le_powers {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hPrimeSet : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    RayNormReciprocity.NormIndex.sUnitSubgroup K S ⊓ (nthPowerSubgroup K n ⊔ localCongruenceInter K S k) ≤ nthPowerSubgroup K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have hNPos : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := exists_kummer_extension hNPos hζ {u}
  have hL' : IsKummerGenerated K n L {u} := by simpa using hL
  have hcyc := isCyclic_gal_of_single_generator hNPos hζ hL'
  have hloc : ∀ p ∈ S, u ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
    intro p hp
    have hle : localCongruenceInter K S k ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      unfold localCongruenceInter
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have hMaximalExclusion : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (unramified_frobenius_eq_one_of_local_power hNPos hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine not_ramified_of_coprime_unit_generators hNPos hζ hL' p hp hnp ?_
      intro v hVInSingleton
      rw [Set.mem_singleton_iff] at hVInSingleton
      subst hVInSingleton
      unfold RayNormReciprocity.NormIndex.sUnitSubgroup at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have hValueOneOnS : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1 := fun p hp =>
    (unramified_frobenius_eq_one_of_local_power hNPos hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    finrank_eq_one_of_unramified_of_frob_eq_one hcyc (isComplex_of_primitiveRoot_three_le hn hζ) hMaximalExclusion S hS hPrimeSet hValueOneOnS
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have hAlphaMemBot : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hAlphaMemBot
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end Deduction2.ZetaDivisibility.CoverStatement
