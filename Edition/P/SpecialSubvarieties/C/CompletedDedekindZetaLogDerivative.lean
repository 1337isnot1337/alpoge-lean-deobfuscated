/- Reading edition
Shows the completed Dedekind zeta function is nonzero for Re s > 1 and computes its
logarithmic derivative as pole terms, half log discriminant, Gamma log derivatives and
minus the Mangoldt series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.H.HeckeLSeriesEulerLogarithm

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

variable (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K]

private lemma complex_abs_discr_ne_zero (K : Type) [Field K] [NumberField K] :
    (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma gamma_complex_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  intro h
  have h2 := ((cpow_eq_zero_iff _ _).mp h).1
  have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact this h2

private lemma differentiableAt_gammaR {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by funext z; simp
  rwa [e] at h

private lemma differentiableAt_gammaC {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero (gamma_complex_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ := by funext z; simp
  rwa [e] at h

theorem completedZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZetaWitness hFE K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hA : (((|(discr K : ℝ)| : ℝ) : ℂ)) ^ (s / 2) ≠ 0 := fun h ↦
    complex_abs_discr_ne_zero K ((cpow_eq_zero_iff _ _).mp h).1
  rw [completedZeta_eq_of_one_lt_re hFE K hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hA)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0))) (pow_ne_zero _ (gamma_complex_ne_zero_of_re_pos hs0)))
    (dedekindZeta_ne_zero (K := K) hs)

theorem logDeriv_completedZeta_eq {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekindZetaWitness hFE K) s / dedekindZetaWitness hFE K s = 1 / s + 1 / (s - 1) +
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) + nrRealPlaces K * (deriv Gammaℝ s / Gammaℝ s) +
      nrComplexPlaces K * (deriv Gammaℂ s / Gammaℂ s) -
      LSeries (fun n ↦ (numberFieldMangoldt K n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  set a : ℂ := (((|(discr K : ℝ)| : ℝ) : ℂ)) with haDef
  have ha : a ≠ 0 := complex_abs_discr_ne_zero K
  have hA : a ^ (s / 2) ≠ 0 := fun h ↦ ha ((cpow_eq_zero_iff _ _).mp h).1
  have hGammaRNe : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hGammaCNe : Gammaℂ s ≠ 0 := gamma_complex_ne_zero_of_re_pos hs0
  have hB : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ hGammaRNe
  have hC : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ hGammaCNe
  have hZetaNe : dedekindZeta K s ≠ 0 := dedekindZeta_ne_zero (K := K) hs
  have d0 : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have dA : DifferentiableAt ℂ (fun z : ℂ ↦ a ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl ha)
  have hGammaRealDiff := differentiableAt_gammaR hs0
  have hGammaComplexDiff := differentiableAt_gammaC hs0
  have hDiffGammaR : DifferentiableAt ℂ (fun z ↦ Gammaℝ z ^ nrRealPlaces K) s := hGammaRealDiff.pow _
  have hDiffGammaC : DifferentiableAt ℂ (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s := hGammaComplexDiff.pow _
  have hDiffZeta : DifferentiableAt ℂ (dedekindZeta K) s := differentiableAt_dedekindZeta (K := K) hs
  have hopen : {z : ℂ | 1 < z.re} ∈ nhds s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hs
  have heq : dedekindZetaWitness hFE K =ᶠ[nhds s] (fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) *
      (fun z : ℂ ↦ a ^ (z / 2)) * (fun z ↦ Gammaℝ z ^ nrRealPlaces K) *
      (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K := by
    filter_upwards [hopen] with z hz
    rw [completedZeta_eq_of_one_lt_re hFE K hz]
    rfl
  rw [← logDeriv_apply, (logDeriv_congr_nhds heq).eq_of_nhds]
  have hProdNe : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1)) s ≠ 0 := mul_ne_zero h0 h1
  have hProdThreeNe : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2))) s ≠ 0 :=
    mul_ne_zero hProdNe hA
  have hProdFourNe : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K)) s ≠ 0 := mul_ne_zero hProdThreeNe hB
  have hProdFourNe2 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K) * (fun z ↦ Gammaℂ z ^ nrComplexPlaces K)) s ≠ 0 :=
    mul_ne_zero hProdFourNe hC
  have hDiffMul := d0.mul d1
  have hDiffProdPow := hDiffMul.mul dA
  have hDiffProdGamma := hDiffProdPow.mul hDiffGammaR
  have hDiffProdZeta := hDiffProdGamma.mul hDiffGammaC
  rw [logDeriv_mul s hProdFourNe2 hZetaNe hDiffProdZeta hDiffZeta, logDeriv_mul s hProdFourNe hC hDiffProdGamma hDiffGammaC, logDeriv_mul s hProdThreeNe hB hDiffProdPow hDiffGammaR,
    logDeriv_mul s hProdNe hA hDiffMul dA]
  rw [logDeriv_mul s h0 h1 d0 d1]
  rw [logDeriv_fun_pow hGammaRealDiff, logDeriv_fun_pow hGammaComplexDiff]
  have e0 : logDeriv (fun z : ℂ ↦ z) s = 1 / s := logDeriv_id' s
  have e1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have eA : logDeriv (fun z : ℂ ↦ a ^ (z / 2)) s =
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ (z / 2)) (a ^ (s / 2) * Complex.log a * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl ha)
    rw [logDeriv_apply, hd.deriv, ofReal_div, ofReal_log (abs_nonneg _), ← haDef]
    push_cast
    field_simp
  have eZ : logDeriv (dedekindZeta K) s = -LSeries (fun n ↦ (numberFieldMangoldt K n : ℂ)) s := by
    rw [logDeriv_apply, ← neg_logDeriv_dedekindZeta_eq (K := K) hs]
    ring
  rw [e0, e1, eA, eZ, logDeriv_apply, logDeriv_apply]
  ring

end ChebyshevBounds

end Deduction2
