/- Reading edition
Relates character sums to weighted Frobenius prime powers in abelian extensions, bounds
their cumulative discrepancy, and expresses prime counts as sums over norms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.SpecialSubvarieties.F.FiniteCharacterOrthogonality
import P.SpecialSubvarieties.F.FrobeniusPrimePowerWeights
import P.SpecialSubvarieties.C.ChebotarevWeightComparison

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem norm_galois_character_eq_one (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  norm_char_eq_one2 ψ σ

theorem abelian_character_sum_im_eq_zero (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (characterWeightedCoeff hr σ n).im = 0 :=
  im_charWeightedCoeff_eq_zero hr hab σ n

theorem scaled_frobenius_weight_le_sum_re (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n ≤ (characterWeightedCoeff hr σ n).re :=
  card_mul_frobWeight_le_re hr hab σ n

theorem sum_character_discrepancy_le (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n) ≤
      2 * logAbsDiscriminant L * Real.log x :=
  sum_weight_excess_le_logDisc hr hab σ x hx

theorem frobenius_weight_nonneg (σ : Gal(L/K)) (n : ℕ) : 0 ≤ frobeniusPrimePowerWeight σ n :=
  frobeniusWeight_nonneg σ n

theorem frobenius_weight_at_prime (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    frobeniusPrimePowerWeight σ p = (frobeniusPrimeCountAtNorm σ p : ℝ) * Real.log p :=
  frobeniusWeight_prime σ hp

theorem count_mul_log_le_frobenius_weight (σ : Gal(L/K)) (n : ℕ) :
    (frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n ≤ frobeniusPrimePowerWeight σ n :=
  count_mul_log_le_frobeniusWeight σ n

theorem scaled_weight_le_finrank_mangoldt (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  galois_card_mul_weight_le σ n

theorem frobenius_count_eq_sum_norm_counts (σ : Gal(L/K)) (x : ℝ) :
    (primeIdealCount (frobeniusPrimes σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (frobeniusPrimeCountAtNorm σ n : ℝ) :=
  frobeniusPrimeCount_eq_sum σ x

end

end Chebotarev
end Deduction2
