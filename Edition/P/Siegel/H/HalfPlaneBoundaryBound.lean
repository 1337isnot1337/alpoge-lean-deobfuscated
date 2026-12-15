/- Reading edition
Proves that a bounded function holomorphic on a closed lower-shifted half plane has its
value at the origin bounded by its supremum along the boundary line.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false
noncomputable section
open Complex Filter

namespace Siegel2.HalfPlaneMaximumPrinciple

theorem norm_at_zero_le_boundary_bound {F : ℂ → ℂ} {η A B : ℝ} (hη : 0 ≤ η)
    (hd : ∀ z : ℂ, -η ≤ z.im → DifferentiableAt ℂ F z)
    (hA : ∀ z : ℂ, -η ≤ z.im → ‖F z‖ ≤ A)
    (hB : ∀ x : ℝ, ‖F ((x : ℂ) - (η : ℂ) * I)‖ ≤ B) : ‖F 0‖ ≤ B := by
  set G : ℂ → ℂ := fun w => F (I * w - (η : ℂ) * I) with hG
  have hImEq : ∀ w : ℂ, (I * w - (η : ℂ) * I).im = w.re - η := fun w => by simp
  have hDiffAt : ∀ w : ℂ, 0 ≤ w.re → DifferentiableAt ℂ G w := fun w hw =>
    (hd _ (by rw [hImEq]; linarith)).comp w (by fun_prop)
  have hNormBound : ∀ w : ℂ, 0 ≤ w.re → ‖G w‖ ≤ A := fun w hw => hA _ (by rw [hImEq]; linarith)
  have hClosureSubset : closure {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
    closure_minimal (fun z (hz : 0 < z.re) => show 0 ≤ z.re from le_of_lt hz)
      (isClosed_le continuous_const continuous_re)
  have hdc : DiffContOnCl ℂ G {z : ℂ | 0 < z.re} :=
    ⟨fun w hw => (hDiffAt w (le_of_lt hw)).differentiableWithinAt,
      fun w hw => (hDiffAt w (hClosureSubset hw)).continuousAt.continuousWithinAt⟩
  have hGrowth : ∃ c < (2 : ℝ), ∃ B',
      G =O[Bornology.cobounded ℂ ⊓ Filter.principal {z : ℂ | 0 < z.re}]
        fun z => Real.exp (B' * ‖z‖ ^ c) := by
    refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound (max A 0) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact (hNormBound z (le_of_lt hz)).trans (le_max_left _ _)
  have hBddReal : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖G x‖ :=
    ⟨A, Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨0, fun x hx => hNormBound x (by simpa using hx)⟩)⟩
  have hImagAxisBound : ∀ x : ℝ, ‖G (x * I)‖ ≤ B := fun x => by
    have h : I * ((x : ℂ) * I) - (η : ℂ) * I = ((-x : ℝ) : ℂ) - (η : ℂ) * I := by
      push_cast; linear_combination (x : ℂ) * I_sq
    simpa only [hG, h] using hB (-x)
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real hdc hGrowth hBddReal hImagAxisBound
    (z := (η : ℂ)) (by simpa using hη)
  have h0 : I * (η : ℂ) - (η : ℂ) * I = 0 := by ring
  simpa only [hG, h0] using key

end Siegel2.HalfPlaneMaximumPrinciple
