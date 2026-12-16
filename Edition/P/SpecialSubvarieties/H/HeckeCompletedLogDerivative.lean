/- Reading edition
Computes the logarithmic derivative of gamma factor times Hecke L-series for Re s > 1 as
an explicit gamma logarithmic derivative term minus the twisted von Mangoldt L-series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.H.HeckeGammaFactorProduct

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem logDeriv_completed_hecke_eq {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.heckeGammaFactor s * c.lSeries s) s =
      Core.completionLogDeriv 0 (nrRealPlaces K - c.realSignPlaces.card + nrComplexPlaces K)
        (c.realSignPlaces.card + nrComplexPlaces K) 1 s - LSeries c.twistedMangoldt s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have hGammaDiff2 : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have hGammaDiff : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (hGammaDiff2 h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have hProdEq : (fun s => c.heckeGammaFactor s * c.lSeries s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.realSignPlaces.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.realSignPlaces.card + nrComplexPlaces K)) * c.lSeries s := by
    funext z
    rw [gammaFactor_eq_gammaR_powers]
  rw [hProdEq]
  have hGammaPowNeZero := pow_ne_zero (nrRealPlaces K - c.realSignPlaces.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have hPowNeZero := pow_ne_zero (c.realSignPlaces.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (hGammaDiff2 h0).pow (nrRealPlaces K - c.realSignPlaces.card + nrComplexPlaces K)
  have hPowDiff := hGammaDiff.pow (c.realSignPlaces.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.realSignPlaces.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.realSignPlaces.card + nrComplexPlaces K))
      (g := c.lSeries) s (mul_ne_zero hGammaPowNeZero hPowNeZero) (HeckeCharacter.lSeries_ne_zero c hs) (dA.mul hPowDiff)
      (HeckeCharacter.differentiableAt_lSeries c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.realSignPlaces.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.realSignPlaces.card + nrComplexPlaces K))
      s hGammaPowNeZero hPowNeZero dA hPowDiff, logDeriv_fun_pow (hGammaDiff2 h0), logDeriv_fun_pow hGammaDiff]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.lSeries s = -LSeries c.twistedMangoldt s := by
    rw [logDeriv_apply, ← HeckeCharacter.neg_logDeriv_lSeries_eq c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.completionLogDeriv, sub_eq_add_neg]

end

end Chebotarev
end Deduction2
