/- Reading edition
Assuming the stated Riemann hypothesis predicate and the functional equation hypothesis,
proves every zero of the chosen completed Dedekind zeta function of a number field has
real part 1/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

theorem completedZeta_zero_re_eq_half (hL : internalERH) (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K]
    {s : ℂ} (h : dedekindZetaWitness hFE K s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, hZSpec, hZBound, hZRelation⟩ := hL K
  have ha : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    exact_mod_cast abs_ne_zero.mpr this
  have hAbsDiscrCpowNeZero : ∀ t : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2) ≠ 0 := fun t => by
    rw [cpow_def_of_ne_zero ha]; exact exp_ne_zero _
  have hd : Differentiable ℂ (fun t : ℂ => dedekindZetaWitness hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) := by
    have h1 : Differentiable ℂ (fun t : ℂ => (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹) :=
      ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl ha)).inv hAbsDiscrCpowNeZero
    exact (((differentiable_completedZeta hFE K).mul h1).mul (differentiable_Gammaℝ_inv.pow _)).mul
      (differentiable_Gammaℂ_inv.pow _)
  have hg : Differentiable ℂ (fun t : ℂ => t * Z t) := differentiable_id.mul hZSpec
  have heq : (fun t : ℂ => dedekindZetaWitness hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) =
      fun t : ℂ => t * Z t := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
      (fun z _ => hg.analyticAt z) (z₀ := 2)
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with t ht
    have ht' : 1 < t.re := ht
    have hR : Gammaℝ t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hC : Gammaℂ t ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by linarith))
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact exp_ne_zero _
    have hA := hAbsDiscrCpowNeZero t
    rw [completedZeta_eq_of_one_lt_re hFE K ht', hZBound t ht', inv_pow, inv_pow]
    field_simp
  have key : ∀ t : ℂ, 0 < t.re → dedekindZetaWitness hFE K t = 0 → t.re = 1 / 2 := by
    intro t ht h0
    have h2 : t * Z t = 0 := by
      have h3 := congrFun heq t
      rw [← h3, h0]
      simp
    have hTNeZero : t ≠ 0 := by
      rintro rfl
      simp at ht
    exact hZRelation t ht ((mul_eq_zero.mp h2).resolve_left hTNeZero)
  rcases lt_or_ge 0 s.re with hs | hs
  · exact key s hs h
  · have h4 := key (1 - s) (by rw [sub_re, one_re]; linarith) (by rw [completedZeta_one_sub]; exact h)
    rw [sub_re, one_re] at h4
    linarith

end ChebyshevBounds

end Deduction2
