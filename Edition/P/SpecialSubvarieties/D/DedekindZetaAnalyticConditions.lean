/- Reading edition
Uses gamma-factor log-derivative identities, a functional equation hypothesis and a growth
hypothesis to show the completed Dedekind zeta satisfies the analytic axioms used for
explicit formulas, plus a reflection symmetry.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.N.NumberFieldMangoldtBounds
import P.SpecialSubvarieties.C.CompletedDedekindZetaRiemannHypothesis
import P.SpecialSubvarieties.C.CompletedDedekindZetaGrowth
import P.SpecialSubvarieties.C.CompletedDedekindZetaLogDerivative
import P.SpecialSubvarieties.C.ConjugationSymmetryOfCompletedZeta

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

private lemma differentiableAt_gammaR_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma logDeriv_gammaC_eq_sum_gammaR {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hGammaDup : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, hGammaDup, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (differentiableAt_gammaR_of_re_pos hs)
    ((differentiableAt_gammaR_of_re_pos hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (differentiableAt_gammaR_of_re_pos hs1) hg
  rw [hc]
  simp

theorem dedekind_satisfies_analytic_conditions (hL : internalERH) (hFE : dedekindZetaFunctionalEquation) (hO : completedHeckeGrowthBound) (K : Type) [Field K]
    [NumberField K] :
    Core.satisfiesAnalyticConditions (dedekindZetaWitness hFE K) (fun n ↦ (numberFieldMangoldt K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨differentiable_completedZeta hFE K, completed_dedekind_growth_bound hFE hO K, fun s h ↦ completedZeta_zero_re_eq_half hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (numberFieldMangoldt_nonneg n)]
    refine (numberFieldMangoldt_le_degree_mul n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, logDeriv_completedZeta_eq hFE K hs, logDeriv_gammaC_eq_sum_gammaR hs0, ← logDeriv_apply]
    unfold Core.completionLogDeriv
    push_cast
    ring

theorem dedekind_completed_reflected_symmetry (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K] :
    Core.hasReflectedNormSymmetry (dedekindZetaWitness hFE K) := by
  intro s
  rw [completedZeta_one_sub hFE K, completedZeta_conj hFE K, Complex.norm_conj]

end ChebyshevBounds

end Deduction2
