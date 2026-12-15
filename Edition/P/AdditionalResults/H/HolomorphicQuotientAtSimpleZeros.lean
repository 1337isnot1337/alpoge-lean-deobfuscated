/- Reading edition
P.M75267 · Dividing by a function that vanishes at the same points

For functions g and s of a complex variable, let q = g/s where s ≠ 0 and q = g′/s′ where
s = 0 (source lines 10–11, `extendedQuotient`). If g vanishes wherever s does, then
s · q = g at every point, including the zeros of s (lines 20–23).

Suppose g and s are holomorphic on an open set U, and at each zero of s in U we have
g = 0 and s′ ≠ 0. Then q is holomorphic on U (lines 25–58). Near a zero z the proof passes
to the difference quotients G(w) = g(w)/(w − z) and S(w) = s(w)/(w − z), with G(z) = g′(z)
and S(z) = s′(z). Both are holomorphic. The hypothesis s′(z) ≠ 0 keeps S away from 0 near
z, so q = G/S there. For s(w) = w² − 1 and g(w) = w⁴ − 1 this gives q(1) = 4/2 = 2, the
value of w² + 1.

Lines 60–81 add continuity up to the boundary, assuming that g is continuous on the closure
of U, that s is holomorphic everywhere and that s has no zero on the boundary. The maximum
principle needs q in this form. P.M23739 takes s(w) = wⁿ − rⁿ on the unit disc, and P.M49429
takes s(t) = sin(πnt) on a horizontal strip.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

open Complex Set Filter Topology

noncomputable def extendedQuotient (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem extended_quotient_of_ne_zero {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : extendedQuotient g s z = g z / s z := by
  simp [extendedQuotient, h]

theorem extended_quotient_of_zero {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    extendedQuotient g s z = deriv g z / deriv s z := by
  simp [extendedQuotient, h]

theorem mul_extended_quotient {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * extendedQuotient g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [extended_quotient_of_ne_zero h]; field_simp

theorem differentiable_at_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (hSimpleZeros : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (extendedQuotient g s) z := by
  have hUNhds : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨hgZero, hds⟩ := hSimpleZeros h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope hUNhds).2 hg
    have hDslopeDiff : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope hUNhds).2 hs
    have hdPrime : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (hDslopeDiff.differentiableAt hUNhds).continuousAt
    have hEventually25 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne hdPrime
    have heq : extendedQuotient g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [hEventually25] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [extended_quotient_of_zero h0, dslope_same, dslope_same]
      · have hwzNe : w - z ≠ 0 := sub_ne_zero.2 hwz
        have hNeZero53 : s w ≠ 0 := by
          intro hNeZero53; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, hNeZero53, h0]; simp
        rw [extended_quotient_of_ne_zero hNeZero53, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, hgZero, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt hUNhds).div (hDslopeDiff.differentiableAt hUNhds) hdPrime).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt hUNhds).continuousAt
    have hEventually25 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : extendedQuotient g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [hEventually25] with w hw; rw [extended_quotient_of_ne_zero hw]
    exact ((hg.differentiableAt hUNhds).div (hs.differentiableAt hUNhds) h0).congr_of_eventuallyEq heq

theorem differentiable_on_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hSimpleZeros : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (extendedQuotient g s) U :=
  fun z hz => (differentiable_at_extended_quotient hU hg hs hz (hSimpleZeros z hz)).differentiableWithinAt

theorem continuous_on_extended_quotient {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hCont15 : ContinuousOn g F) (hContS : Continuous s)
    (hSimpleZeros : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (extendedQuotient g s) F := by
  intro z hz
  by_cases hMemU8 : z ∈ U
  · exact (differentiable_at_extended_quotient hU hg hs hMemU8 (hSimpleZeros z hMemU8)).continuousAt.continuousWithinAt
  · have h0 := hout z hz hMemU8
    have hEventually25 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hContS.continuousAt.eventually_ne h0
    have heq : extendedQuotient g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds hEventually25] with w hw; rw [extended_quotient_of_ne_zero hw]
    exact ((hCont15 z hz).div hContS.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (extended_quotient_of_ne_zero h0)

theorem diff_cont_on_cl_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (hCont15 : ContinuousOn g (closure U))
    (hSimpleZeros : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (extendedQuotient g s) U :=
  ⟨differentiable_on_extended_quotient hU hg hs.differentiableOn hSimpleZeros,
    continuous_on_extended_quotient hU hg hs.differentiableOn hCont15 hs.continuous hSimpleZeros hout⟩

end CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation
