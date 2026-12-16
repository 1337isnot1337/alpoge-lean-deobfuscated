/- Reading edition
Defines twisted and untwisted prime-power logarithmic coefficients and extracts an entire
symmetric completed zeta function from the assumed functional equation.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

noncomputable def twistedMangoldt (c : HeckeCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def trivialValue : HeckeCharacter K where
  toFun _ := 1
  modulus := ⊤
  realSignPlaces := ∅
  modulus_ne_bot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end HeckeCharacter

namespace ChebyshevBounds

noncomputable def numberFieldMangoldt (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def dedekindZetaWitness (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K]

theorem differentiable_completedZeta : Differentiable ℂ (dedekindZetaWitness hFE K) :=
  (hFE K).choose_spec.1

theorem completedZeta_one_sub (s : ℂ) : dedekindZetaWitness hFE K (1 - s) = dedekindZetaWitness hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem completedZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : dedekindZetaWitness hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end ChebyshevBounds

end Deduction2
