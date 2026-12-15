/- Reading edition
For Re s > 1 shows Hecke L-series and ζ_K are exponentials of twisted von Mangoldt series,
hence nonzero and differentiable, with negative log derivative given by twisted Mangoldt
L-series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.T.TrivialHeckeCharacterAndCoefficients
import P.Analytic.H.HeckeCoefficientAbsoluteConvergence
import P.Analytic.N.NumberFieldMangoldtBounds
import P.Analytic.H.HeckeLogarithmicDerivativeIdentity
import P.Analytic.L.LSeriesExponentialLogDerivative

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private theorem norm_term_le_vonMangoldt_term (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem summable_norm_term_of_vonMangoldt_bound (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_le_vonMangoldt_term d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem norm_lSeries_le_vonMangoldt_sum (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := summable_norm_term_of_vonMangoldt_bound d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (norm_term_le_vonMangoldt_term d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem norm_twistedMangoldt_le2 (c : HeckeCharacter K) (n : ℕ) :
    ‖c.twistedMangoldt n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.norm_twistedMangoldt_le n).trans (ChebyshevBounds.numberFieldMangoldt_le_degree_mul n)

theorem twistedMangoldt_summable (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.twistedMangoldt s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (summable_norm_term_of_vonMangoldt_bound _ _ (norm_twistedMangoldt_le2 c) s hs)

theorem lSeries_eq_exp_log_series (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    c.lSeries s = exp (LSeries (fun n ↦ c.twistedMangoldt n / (Real.log n : ℂ)) s) := by
  exact (ChebyshevBounds.lseries_exp_and_logDeriv_of_convolution c.coeff_one2 (fun s hs ↦ c.coeff_lSeriesSummable hs)
    (fun s hs ↦ c.twistedMangoldt_summable hs) c.conv_twistedMangoldt_coeff_eq_log hs).1

theorem lSeries_ne_zero (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) : c.lSeries s ≠ 0 := by
  rw [lSeries_eq_exp_log_series c hs]
  exact Complex.exp_ne_zero _

theorem neg_logDeriv_lSeries_eq (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.lSeries s / c.lSeries s = LSeries c.twistedMangoldt s := by
  exact (ChebyshevBounds.lseries_exp_and_logDeriv_of_convolution c.coeff_one2 (fun s hs ↦ c.coeff_lSeriesSummable hs)
    (fun s hs ↦ c.twistedMangoldt_summable hs) c.conv_twistedMangoldt_coeff_eq_log hs).2

theorem differentiableAt_lSeries (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.lSeries s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.abscissa_le_one (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem norm_twisted_lSeries_le (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.twistedMangoldt s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact norm_lSeries_le_vonMangoldt_sum _ _ (norm_twistedMangoldt_le2 c) s hs

end HeckeCharacter

namespace ChebyshevBounds

variable {K : Type*} [Field K] [NumberField K]

private theorem dedekindZeta_eq_trivial_lSeries (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (HeckeCharacter.trivialValue K).lSeries :=
  funext fun s ↦ (HeckeCharacter.one_lSeries_eq_dedekindZeta s).symm

private theorem mangoldt_eq_trivial_twisted (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (numberFieldMangoldt K n : ℂ) = (HeckeCharacter.trivialValue K).twistedMangoldt n :=
  (HeckeCharacter.trivialCharacter_twistedMangoldt_eq n).symm

private theorem mangoldt_fun_eq_trivial_twisted (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (numberFieldMangoldt K n : ℂ)) = (HeckeCharacter.trivialValue K).twistedMangoldt :=
  funext (mangoldt_eq_trivial_twisted K)

theorem mangoldt_lSeries_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (numberFieldMangoldt K n : ℂ)) s := by
  rw [mangoldt_fun_eq_trivial_twisted K]
  exact (HeckeCharacter.trivialValue K).twistedMangoldt_summable hs

theorem dedekindZeta_eq_exp_series {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (numberFieldMangoldt K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [mangoldt_eq_trivial_twisted K, dedekindZeta_eq_trivial_lSeries K]
  exact (HeckeCharacter.trivialValue K).lSeries_eq_exp_log_series hs

theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_trivial_lSeries K]
  exact (HeckeCharacter.trivialValue K).lSeries_ne_zero hs

theorem neg_logDeriv_dedekindZeta_eq {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (numberFieldMangoldt K n : ℂ)) s := by
  rw [dedekindZeta_eq_trivial_lSeries K, mangoldt_fun_eq_trivial_twisted K]
  exact (HeckeCharacter.trivialValue K).neg_logDeriv_lSeries_eq hs

theorem differentiableAt_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [dedekindZeta_eq_trivial_lSeries K]
  exact (HeckeCharacter.trivialValue K).differentiableAt_lSeries hs

theorem norm_mangoldt_lSeries_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (numberFieldMangoldt K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [mangoldt_fun_eq_trivial_twisted K]
  exact (HeckeCharacter.trivialValue K).norm_twisted_lSeries_le hs

end ChebyshevBounds

end Deduction2
