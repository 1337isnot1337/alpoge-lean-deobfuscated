/- Reading edition
Shows that real powers, Γ_ℝ, Γ_ℂ, the Dedekind zeta function, and the completed zeta
function chosen from an assumed functional equation all commute with complex conjugation.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

private theorem ofReal_cpow_conj (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    (a : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((a : ℂ) ^ z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg ha]; exact Real.pi_pos.ne), conj_ofReal]

private theorem gammaR_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← ofReal_cpow_conj Real.pi Real.pi_pos.le]
  simp [map_div₀, map_neg, map_ofNat]

private theorem gammaC_conj (s : ℂ) : Gammaℂ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℂ s) := by
  have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, ← Gamma_conj, h2,
    ← ofReal_cpow_conj (2 * Real.pi) (by positivity)]
  simp [map_neg, map_ofNat]

private theorem dedekindZeta_conj (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K (starRingEnd ℂ s) = starRingEnd ℂ (dedekindZeta K s) := by
  simp only [dedekindZeta, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [LSeries.term_def]
  split_ifs with h
  · simp
  · rw [map_div₀, conj_natCast]
    congr 1
    have := ofReal_cpow_conj (n : ℝ) n.cast_nonneg s
    simpa using this

theorem completedZeta_conj (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZetaWitness hFE K (starRingEnd ℂ s) = starRingEnd ℂ (dedekindZetaWitness hFE K s) := by
  have hd := differentiable_completedZeta hFE K
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (dedekindZetaWitness hFE K (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hd (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have hConj (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (dedekindZetaWitness hFE K (starRingEnd ℂ z)) = dedekindZetaWitness hFE K z := by
    have hz' : 1 < (starRingEnd ℂ z).re := by rwa [conj_re]
    have h1 : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (starRingEnd ℂ z / 2) =
        starRingEnd ℂ (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2)) := by
      rw [← ofReal_cpow_conj _ (abs_nonneg _)]
      simp [map_div₀, map_ofNat]
    rw [completedZeta_eq_of_one_lt_re hFE K hz', completedZeta_eq_of_one_lt_re hFE K hz, h1, gammaR_conj, gammaC_conj, dedekindZeta_conj]
    simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_conj]
  have heq : Set.EqOn (fun z ↦ starRingEnd ℂ (dedekindZetaWitness hFE K (starRingEnd ℂ z))) (dedekindZetaWitness hFE K) Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq (hd.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hConj)
  have := heq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

end ChebyshevBounds

end Deduction2
