/- Reading edition
Establishes an explicit 864 M bound and a uniform linear bound on the logarithmic
derivative norm on the closed disk of radius 13/8 for an entire function nonvanishing and
exponentially bounded on radius 7/4.
-/

module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ZetaTheory.EntireDiskEstimates

open Complex Metric

namespace LogDerivBounds

theorem norm_sub_le_add_of_le {w z c : ℂ} {a b : ℝ} (hw : ‖w - z‖ ≤ a) (hz : ‖z - c‖ ≤ b) :
    ‖w - c‖ ≤ a + b :=
  calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    _ ≤ a + b := add_le_add hw hz

theorem norm_logDeriv_le_of_exp_bound {g : ℂ → ℂ} {c : ℂ} {A M : ℝ} (hg : Differentiable ℂ g)
    (hz : ∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) (hM : 0 < M) (hALeM2 : A ≤ M)
    (hb : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖) {z : ℂ}
    (hzDist2 : ‖z - c‖ ≤ 13 / 8) : ‖logDeriv g z‖ ≤ 864 * M := by
  have hball : ∀ w ∈ ball c (7 / 4), ‖w - c‖ ≤ 7 / 4 :=
    fun w hw => (mem_ball_iff_norm.1 hw).le
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c (7 / 4)) :=
    (hg.differentiableOn.deriv isOpen_ball).div hg.differentiableOn
      (fun w hw => hz w (hball w hw))
  obtain ⟨F, hF0, hF⟩ := hdiff.isExactOn_ball.with_val_at c 0
  have hFDifferentiableOn : DifferentiableOn ℂ F (ball c (7 / 4)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have hH : ∀ w ∈ ball c (7 / 4), g w * cexp (-F w) = g c * cexp (-F c) := by
    intro w hw
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (7 / 4)).isPreconnected
      (f := fun w => g w * cexp (-F w)) ?_ ?_ hw (mem_ball_self (by norm_num))
    · exact hg.differentiableOn.mul hFDifferentiableOn.neg.cexp
    · intro x hx
      have hd : HasDerivAt (fun w => g w * cexp (-F w))
          (deriv g x * cexp (-F x) + g x * (cexp (-F x) * (-(deriv g x / g x)))) x :=
        (hg x).hasDerivAt.mul (hF x hx).neg.cexp
      rw [hd.deriv, Pi.zero_apply]
      have hgx : g x * (deriv g x / g x) = deriv g x := mul_div_cancel₀ _ (hz x (hball x hx))
      linear_combination (-cexp (-F x)) * hgx
  have hFReLeM : ∀ w ∈ ball c (7 / 4), (F w).re ≤ M := by
    intro w hw
    have h := hH w hw
    rw [hF0, neg_zero, Complex.exp_zero, mul_one] at h
    have he : g w = g c * cexp (F w) :=
      calc g w = g w * cexp (-F w) * cexp (F w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = g c * cexp (F w) := by rw [h]
    have hNormGCPos : 0 < ‖g c‖ := norm_pos_iff.2 (hz c (by rw [sub_self, norm_zero]; norm_num))
    have h2 := hb w (hball w hw)
    rw [he, norm_mul, Complex.norm_exp, mul_comm] at h2
    exact (Real.exp_le_exp.1 (le_of_mul_le_mul_right h2 hNormGCPos)).trans hALeM2
  have hbc : ∀ u, ‖u - c‖ ≤ 27 / 16 → ‖F u‖ ≤ 54 * M := by
    intro u hu
    have hShiftedFDifferentiableOn : DifferentiableOn ℂ (fun w => F (c + w)) (ball 0 (7 / 4)) := by
      refine hFDifferentiableOn.comp (by fun_prop) ?_
      intro w hw
      simpa [mem_ball_iff_norm] using hw
    have hmaps : Set.MapsTo (fun w => F (c + w)) (ball 0 (7 / 4)) {z | z.re ≤ M} :=
      fun w hw => hFReLeM _ (by simpa [mem_ball_iff_norm] using hw)
    have hmem : u - c ∈ ball (0 : ℂ) (7 / 4) := by
      rw [mem_ball_zero_iff]
      linarith
    have h := Complex.borelCaratheodory_zero hM hShiftedFDifferentiableOn hmaps (by norm_num) hmem (by simpa using hF0)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (u - c)]
  have hFDiffContOnCl : DiffContOnCl ℂ F (ball z (1 / 16)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num)]
    refine hFDifferentiableOn.mono fun w hw => ?_
    rw [mem_ball_iff_norm]
    rw [mem_closedBall_iff_norm] at hw
    linarith [norm_sub_le_add_of_le hw hzDist2]
  have hzb : z ∈ ball c (7 / 4) := by
    rw [mem_ball_iff_norm]
    linarith
  have hNormDerivBound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 54 * M)
    (by norm_num) hFDiffContOnCl fun w hw => hbc w (by
      rw [mem_sphere_iff_norm] at hw
      linarith [norm_sub_le_add_of_le hw.le hzDist2])
  rw [(hF z hzb).deriv] at hNormDerivBound
  rw [logDeriv_apply]
  calc _ ≤ 54 * M / (1 / 16) := hNormDerivBound
    _ = 864 * M := by ring

end LogDerivBounds

theorem exists_logDeriv_linear_bound : ∃ K : ℝ, ∀ (g : ℂ → ℂ) (c : ℂ) (A : ℝ), Differentiable ℂ g →
    (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) → 0 ≤ A →
    (∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖) →
    ∀ z, ‖z - c‖ ≤ 13 / 8 → ‖logDeriv g z‖ ≤ K * A := by
  refine ⟨864, fun g c A hg hz hA hb z hzDist2 => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 864 := div_pos hε (by norm_num)
  have h := LogDerivBounds.norm_logDeriv_le_of_exp_bound hg hz (M := A + ε / 864) (by linarith)
    (by linarith) hb hzDist2
  linarith

end ZetaTheory.EntireDiskEstimates
