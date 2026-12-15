/- Reading edition
Bounds the number of unramified primes with prescribed Frobenius by summing a prime power
indicator weighted by conjugacy density and absolute extension degree.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.SpecialSubvarieties.A.AbelianFrobeniusCoefficientBounds
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealCountMangoldtSplit
import P.Analytic.N.NumberFieldMangoldtBounds

namespace Deduction2
namespace ExplicitEstimates

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem norm_count_le_prime_power_indicator (σ : Gal(L/K)) (n : ℕ) :
    (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) ≤
      conjugacyClassDensity σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ conjugacyClassDensity σ * Module.finrank ℚ L := by
    unfold conjugacyClassDensity; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : Chebotarev.frobeniusPrimeCountAtNorm σ n = 0 := by
      unfold Chebotarev.frobeniusPrimeCountAtNorm
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hNBound
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 hNBound)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hNBound)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have hLogNPos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := Chebotarev.count_mul_log_le_frobenius_weight σ n
    have h2 := Chebotarev.scaled_weight_le_finrank_mangoldt σ n
    have hc0 : (0 : ℝ) ≤ Chebotarev.frobeniusPrimeCountAtNorm σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this hLogNPos
      have h5 : (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have hFinrankDivCardLe : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          conjugacyClassDensity σ * Module.finrank ℚ L := by
        unfold conjugacyClassDensity
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon hLogNPos]
      simp only [mul_zero]
      exact this

theorem frobenius_count_le_prime_power_count (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (primeIdealCount (frobeniusPrimes σ) x : ℝ) ≤
      conjugacyClassDensity σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [Chebotarev.frobenius_count_eq_sum_norm_counts, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := norm_count_le_prime_power_indicator σ n
  split_ifs at this ⊢ <;> simpa using this

end ExplicitEstimates
end Deduction2
