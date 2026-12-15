/- Reading edition
Uses bounds on sums of logarithms of character L-series norms to bound the associated
quotient index by the Galois extension degree.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.S.SplitPrimeZetaSumCharacterBound
import P.Analytic.N.NormPrimesInTrivialRayClass
import P.Analytic.P.PrimeNormZetaSumDegreeBound
import P.Analytic.N.NonPrimeNormPrimeZetaBounded
import P.Analytic.L.LogDedekindZetaBelowPrimeIdealSum
import P.Analytic.D.DedekindZetaLogAsymptoticNearOne
import P.Analytic.H.HeckeLSeriesBoundedByDedekindZeta
import P.Analytic.N.NonprincipalHeckeLSeriesBoundedNearOne
import P.Analytic.L.LogPoleCoefficientComparison
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.F.FiniteMonoidCharacterOrthogonality
import P.Analytic.P.PrimeIdealZetaSumMonotonicity
import P.Analytic.R.RayCharacterOrthogonality
import P.Analytic.R.RayNormPrimeSets
import P.Analytic.R.RayClassCharacterHecke
import P.Analytic.H.HeckeLSeriesEulerLogarithm

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

private lemma sum_log_norm_LSeries_le_log_zeta (hH : heckeAnalyticContinuation) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (ResidueRing.RayNormQuotient K M m)] [Finite (ResidueRing.RayNormQuotient K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : ResidueRing.RayNormQuotient K M m →* ℂˣ, Real.log ‖(ResidueRing.rayCharacterToHecke hm χ).lSeries s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : ResidueRing.RayNormQuotient K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(ResidueRing.rayCharacterToHecke hm χ).lSeries s‖ ≤ B := fun χ hχ =>
    ResidueRing.lSeries_bounded_near_one_of_nonprincipal hH _ (ResidueRing.rayCharacterToHecke_not_principal hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (ResidueRing.RayNormQuotient K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 hsBound9 => ?_⟩
  have hOneLtReS : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : ResidueRing.RayNormQuotient K M m →* ℂˣ, 0 < ‖(ResidueRing.rayCharacterToHecke hm χ).lSeries s‖ :=
    fun χ => norm_pos_iff.mpr (HeckeCharacter.lSeries_ne_zero _ hOneLtReS)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ResidueRing.RayNormQuotient K M m →* ℂˣ))]
  have h1 : Real.log ‖(ResidueRing.rayCharacterToHecke hm (1 : ResidueRing.RayNormQuotient K M m →* ℂˣ)).lSeries s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (ResidueRing.norm_lSeries_le_dedekindZeta _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : ResidueRing.RayNormQuotient K M m →* ℂˣ),
      Real.log ‖(ResidueRing.rayCharacterToHecke hm χ).lSeries s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : ResidueRing.RayNormQuotient K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 hsBound9).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : ResidueRing.RayNormQuotient K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma quotient_card_le_finrank (hH : heckeAnalyticContinuation) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (ResidueRing.RayNormQuotient K M m)] [Finite (ResidueRing.RayNormQuotient K M m →* ℂˣ)] :
    (Nat.card (ResidueRing.RayNormQuotient K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := ResidueRing.log_dedekindZeta_near_one_bounded K
  obtain ⟨C₂, hC₂⟩ := ResidueRing.log_dedekindZeta_near_one_bounded M
  obtain ⟨C₃, hCThree⟩ := ResidueRing.log_dedekindZeta_le_primeIdealZetaSum M
  obtain ⟨C₄, hCFour⟩ := ResidueRing.prime_norm_zeta_sum_le_degree_mul (K := K) (M := M) hm
  obtain ⟨C₅, hCFive⟩ := ResidueRing.nonprime_norm_zeta_sum_bounded M
  obtain ⟨C₆, hLogNormSumLeLogZeta⟩ := sum_log_norm_LSeries_le_log_zeta hH K M m hm
  set h : ℝ := (Nat.card (ResidueRing.RayNormQuotient K M m) : ℝ) with hHDef2
  set n : ℝ := (Module.finrank K M : ℝ) with hnDef
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ResidueRing.le_of_log_pole_comparison h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, hsBound9⟩ := hs
  have hb := (hCThree s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := ResidueRing.primeIdealZetaSum_mono hcov hs1
  have hPrimeIdealSet := ResidueRing.primeIdealZetaSum_union_le {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := hCFour s hs1
  have hBoundAtS := hCFive s hs1
  have hd := ResidueRing.primeIdealZetaSum_mono (ResidueRing.normPrimesCoprime_subset_trivialRayClassPrimes K M m) hs1
  have he := ResidueRing.card_mul_primeZetaSum_le_sum_log_L (M := M) hm s hs1
  have hf := hLogNormSumLeLogZeta s hs1 hsBound9.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have hScaledLogInvLe := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have hScaledLogZetaMLe := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (ResidueRing.normPrimesCoprime K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have hDoubleScaledLe := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have hScaledTransLe := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have hScaledLogZetaKLe := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [hScaledLogInvLe, hScaledLogZetaMLe, hDoubleScaledLe, hScaledTransLe, hScaledLogZetaKLe]

theorem quotient_index_bound_of_hecke (hH : heckeAnalyticContinuation) : rayNormUpperBound := by
  intro K M _ _ _ _ _ _ m hm
  rw [← ResidueRing.card_rayNormQuotient_eq_index K M m]
  rcases finite_or_infinite (ResidueRing.RayNormQuotient K M m) with hfin | hinf
  · have := ResidueRing.isCancelMul_rayNormQuotient K M m
    have : Finite (ResidueRing.RayNormQuotient K M m →* ℂˣ) := ResidueRing.finite_complex_characters
    exact_mod_cast quotient_card_le_finrank hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end RayNormReciprocity

end Deduction2
