/- Reading edition
Shows that an S-unit whose valuation vector at the maximal ideals of S vanishes comes from
a unit of 𝓞 K, using that factor counts vanish at primes avoiding the generator or
non-maximal ideals.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem count_factors_span_eq_zero_of_not_mem (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem count_factors_eq_zero_of_not_maximal (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have hFactorNeZero := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime hFactorNeZero).mp hpr).isMaximal hFactorNeZero

theorem exists_unit_of_sUnit_valuation_trivial (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S) (hVOne2 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbKNeZero : (b : K) ≠ 0 := by exact_mod_cast hbNeZero
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have hSpanANeBot : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hSpanBNeBot : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hyEqUnits : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) hbKNeZero)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have hVUnitsEq : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) hbKNeZero) := by
    rw [hyEqUnits, map_mul, map_inv, mul_inv_eq_one] at hVOne2
    exact hVOne2
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases hPMaximal2 : P.IsMaximal
    · by_cases hPMem6 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, hPMem6⟩
        have h2 := hV b (Units.mk0 (b : K) hbKNeZero) rfl ⟨P, hPMem6⟩
        rw [hVUnitsEq, h2] at h1
        have h3 : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {b}) P = RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold RayNormReciprocity.NormIndex.primeMultiplicity at h3
        convert h3.symm
      · have : P.IsPrime := hPMaximal2.isPrime
        have hyMem : y ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K P 0 := by
          simp only [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf] at hy
          exact hy P ⟨hPMaximal2, hPMem6⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff P 0 y).mp hyMem
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have hMapBNeZero : algebraMap (𝓞 K) K b ≠ 0 := hbKNeZero
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have hzNeZero : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have hSpanZNeBot : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hSpanXNeBot : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul hSpanANeBot hSpanZNeBot,
          UniqueFactorizationMonoid.normalizedFactors_mul hSpanBNeBot hSpanXNeBot, Multiset.count_add,
          count_factors_span_eq_zero_of_not_mem z P hz, count_factors_span_eq_zero_of_not_mem x P hx,
          add_zero] at hc
        exact hc
    · rw [count_factors_eq_zero_of_not_maximal _ P hPMaximal2, count_factors_eq_zero_of_not_maximal _ P hPMaximal2]
  have hSpanAssoc : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hSpanANeBot hSpanBNeBot).mpr hfac
  have hSpanEq : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp hSpanAssoc).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hSpanEq
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end Deduction2.ZetaDivisibility.CoverStatement
