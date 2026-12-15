/- Reading edition
Shows that an entire function whose modulus is symmetric under s ↦ 1 − s̄ has a purely
imaginary logarithmic derivative at every non-vanishing point of the critical line Re s =
1/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions

namespace Deduction2
namespace Core
namespace LocalZeroCount

open Complex Filter Topology Metric

theorem logDeriv_re_eq_zero_on_critical_line (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (hsym : hasReflectedNormSymmetry P) (t : ℝ) (ht : P ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) :
    (logDeriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re = 0 := by
  set g : ℝ → ℂ := fun σ => P ((σ : ℂ) + (t : ℂ) * I) with hgDef2
  have hg : ∀ σ : ℝ, HasDerivAt g (deriv P ((σ : ℂ) + (t : ℂ) * I)) σ := by
    intro σ
    have h1 : HasDerivAt (fun z : ℂ => P (z + (t : ℂ) * I)) (deriv P ((σ : ℂ) + (t : ℂ) * I))
        (σ : ℂ) := (hP _).hasDerivAt.comp_add_const (σ : ℂ) ((t : ℂ) * I)
    exact h1.comp_ofReal
  set φ : ℝ → ℝ := fun σ => ‖g σ‖ ^ 2 with hPhiDef3
  have hφ : ∀ σ : ℝ, HasDerivAt φ (2 * inner ℝ (g σ) (deriv P ((σ : ℂ) + (t : ℂ) * I))) σ :=
    fun σ => (hg σ).norm_sq
  have hPhiSymm : (fun σ : ℝ => φ (1 - σ)) = φ := by
    funext σ
    simp only [hPhiDef3, hgDef2]
    have e : ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, hsym]
  have hA := (hφ (1 - 1 / 2)).comp_const_sub (1 : ℝ) (1 / 2)
  rw [hPhiSymm] at hA
  have hB := hφ (1 / 2)
  have huniq := hA.unique hB
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e2] at huniq
  have hInnerZero : inner ℝ (g (1 / 2)) (deriv P (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
    linarith
  have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  simp only [hgDef2, hs] at hInnerZero
  rw [Complex.inner] at hInnerZero
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hInnerZero
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  have hnum : (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).re +
      (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).im * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 := by
    linarith
  rw [hnum, zero_div]

end LocalZeroCount
end Core
end Deduction2
