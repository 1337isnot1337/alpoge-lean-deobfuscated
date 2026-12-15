/- Reading edition
Bounds the derivative of the logarithmic derivative at the centre by 4B/R² for a
nonvanishing holomorphic function on a disc of radius 4R whose log modulus grows at most
B.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.H.HolomorphicLogOnBall

namespace Deduction2
namespace Core
namespace ZeroCount

open Complex Filter Topology Metric

theorem deriv_logDeriv_le_of_log_growth (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (hNonzero : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (hLogBound48 : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, hExpEq, hDerivLog⟩ := exists_holomorphic_log_on_ball g c (4 * R) (by positivity) hg hNonzero
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have hReLe : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (hExpEq z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have hReEq : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [hReEq, Real.log_div (norm_ne_zero_iff.mpr (hNonzero z hz)) (norm_ne_zero_iff.mpr (hNonzero c hc))]
    exact hLogBound48 z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact hReLe _ (hmaps w hw)
  have hNormLe : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have hNormEq : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, hNormEq]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, hNormEq] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have hDiffCont : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have hIterDerivLe := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hDiffCont hNormLe
  have hIterDerivTwo : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have hDerivEventually : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) hDerivLog
  rw [hIterDerivTwo, hDerivEventually.deriv_eq] at hIterDerivLe
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at hIterDerivLe
  exact hIterDerivLe

end ZeroCount
end Core
end Deduction2
