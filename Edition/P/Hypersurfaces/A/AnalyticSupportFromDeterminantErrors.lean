/- Reading edition
Uses local Lipschitz control of the logarithmic squared determinant to absorb cubic matrix
approximation errors into an analytic lower support.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
set_option autoImplicit false

noncomputable section
open Filter Topology
namespace SmoothHypersurfaces2.OperatorModel

theorem log_norm_det_sq_locally_lipschitz {p : ℕ} (M₀ : Fin p → Fin p → ℂ) (h : (Matrix.of M₀).det ≠ 0) : ∃ (K ε : ℝ), 0 ≤ K ∧ 0 < ε ∧ ∀ M ∈ Metric.ball M₀ ε, (Matrix.of M).det ≠ 0 ∧
    ∀ M' ∈ Metric.ball M₀ ε, Real.log (‖(Matrix.of M).det‖ ^ 2) ≤ Real.log (‖(Matrix.of M').det‖ ^ 2) + K * dist M M' := by
  have c : ContDiff ℝ 1 fun M : Fin p → Fin p → ℂ => (Matrix.of M).det := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact ContDiff.sum fun s _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℂ _ _)
  obtain ⟨K, s, hs, l⟩ := ((c.contDiffAt.norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 h))).exists_lipschitzOnWith
  obtain ⟨ε, ε0, e⟩ := Metric.mem_nhds_iff.1 (inter_mem hs (c.continuous.continuousAt.eventually_ne h))
  exact ⟨K, ε, K.2, ε0, fun M m => ⟨(e m).2, fun M' m' => sub_le_iff_le_add'.1 ((le_abs_self _).trans (l.dist_le_mul M (e m).1 M' (e m').1))⟩⟩

theorem support_of_cubic_det_approximation (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ) (hAnalytic2 : ∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) (p0 : 0 < Ψ t₀)
    (e0 : ‖(m t₀).det‖ ^ 2 = Ψ t₀) (h : ∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
      ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) : ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
      Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t := by
  have d0 : (m t₀).det ≠ 0 := fun z => by rw [← e0, z] at p0; simp at p0
  obtain ⟨K, ε, K0, ε0, l⟩ := log_norm_det_sq_locally_lipschitz (fun a b => m t₀ a b) d0
  have ad : AnalyticAt ℂ (fun t => (m t).det) t₀ := by
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hAnalytic2 _ _)
  have re : ∀ t, (m t).det ≠ 0 → (2 * Complex.log ((m t).det / (m t₀).det) + (Real.log (Ψ t₀) : ℂ)).re = Real.log (‖(m t).det‖ ^ 2) := fun t n => by
    rw [two_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 n) (norm_ne_zero_iff.2 d0), ← e0,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  refine ⟨fun t => 2 * Complex.log ((m t).det / (m t₀).det) + (Real.log (Ψ t₀) : ℂ), C + K * |C|,
    (analyticAt_const.mul ((ad.div_const).clog (by rw [div_self d0]; exact Complex.one_mem_slitPlane))).add analyticAt_const, by rw [re _ d0, e0, Real.exp_log p0], ?_⟩
  have c1 : ContinuousAt (fun t a b => m t a b) t₀ := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (hAnalytic2 a b).continuousAt
  have c2 : ContinuousAt (fun t : ℂ => |C| * ‖t - t₀‖ ^ 3) t₀ := by fun_prop
  filter_upwards [h, c1.eventually (Metric.ball_mem_nhds _ (half_pos ε0)), c2.eventually (gt_mem_nhds (show |C| * ‖t₀ - t₀‖ ^ 3 < ε / 2 by simpa using ε0))] with t ⟨m', h1, h2⟩ h3 h4
  have hrZeroCond : 0 ≤ |C| * ‖t - t₀‖ ^ 3 := by positivity
  have readIdx : dist (fun a b => m t a b) (fun a b => m' a b) ≤ |C| * ‖t - t₀‖ ^ 3 := (dist_pi_le_iff hrZeroCond).2 fun a => (dist_pi_le_iff hrZeroCond).2 fun b => by
    rw [dist_eq_norm, norm_sub_rev]
    exact (h1 a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have b1 : (fun a b => m t a b) ∈ Metric.ball (fun a b => m t₀ a b) ε := Metric.ball_subset_ball (half_le_self ε0.le) h3
  have b2 : (fun a b => m' a b) ∈ Metric.ball (fun a b => m t₀ a b) ε := by
    have := dist_triangle_left (fun a b => m' a b) (fun a b => m t₀ a b) fun a b => m t a b
    have h5 : dist (fun a b => m t a b) (fun a b => m t₀ a b) < ε / 2 := h3
    exact Metric.mem_ball.2 (by linarith)
  have n1 : (m t).det ≠ 0 := (l _ b1).1
  have hFirstBound4 : m'.det ≠ 0 := (l _ b2).1
  have l1 : Real.log (‖(m t).det‖ ^ 2) ≤ Real.log (‖m'.det‖ ^ 2) + K * dist (fun a b => m t a b) (fun a b => m' a b) := (l _ b1).2 _ b2
  refine le_trans ?_ h2
  rw [re t n1, ← Real.exp_log (pow_pos (norm_pos_iff.2 hFirstBound4) 2), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left readIdx K0]

theorem analytic_determinant_support : AnalyticDeterminantSupport := support_of_cubic_det_approximation

end SmoothHypersurfaces2.OperatorModel
