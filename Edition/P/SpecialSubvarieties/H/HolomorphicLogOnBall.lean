/- Reading edition
Constructs, for a holomorphic nonvanishing function on a disc, a holomorphic logarithm h
vanishing at the centre with exp h = g/g(c) and derivative equal to the logarithmic
derivative of g.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2
namespace Core
namespace ZeroCount

open Complex Filter Topology Metric

theorem exists_holomorphic_log_on_ball (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hNonzero : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h c = 0 ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z / g c) ∧
      ∀ z ∈ ball c r, deriv h z = logDeriv g z := by
  have hU : IsOpen (ball c r) := isOpen_ball
  have hc : c ∈ ball c r := mem_ball_self hr
  have hgcNeZero : g c ≠ 0 := hNonzero c hc
  have han : AnalyticOnNhd ℂ g (ball c r) := hg.analyticOnNhd hU
  have hDerivDiffOn : DifferentiableOn ℂ (deriv g) (ball c r) := han.deriv.differentiableOn
  have hLogDerivDiffOn : DifferentiableOn ℂ (logDeriv g) (ball c r) := by
    have h0 : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) := hDerivDiffOn.div hg hNonzero
    convert h0 using 1
    funext z
    exact logDeriv_apply g z
  obtain ⟨H, hHDeriv, hH⟩ := hLogDerivDiffOn.isExactOn_ball.with_val_at c 0
  refine ⟨H, ?_, hHDeriv, ?_, ?_⟩
  · intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have hgd : ∀ w ∈ ball c r, HasDerivAt g (deriv g w) w := fun w hw =>
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hu : ∀ w ∈ ball c r,
        HasDerivAt (fun v => g v * Complex.exp (-(H v))) 0 w := by
      intro w hw
      have h1 := (hgd w hw).mul ((hH w hw).neg.cexp)
      convert h1 using 1
      have hw0 : g w ≠ 0 := hNonzero w hw
      rw [logDeriv_apply]
      field_simp
      ring
    have hconst : g z * Complex.exp (-(H z)) = g c * Complex.exp (-(H c)) :=
      hU.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hu w hw).deriv) hz hc
    rw [hHDeriv, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hconst
    have hE : Complex.exp (H z) ≠ 0 := Complex.exp_ne_zero (H z)
    rw [eq_div_iff hgcNeZero, ← hconst]
    field_simp
  · intro z hz
    exact (hH z hz).deriv

end ZeroCount
end Core
end Deduction2
