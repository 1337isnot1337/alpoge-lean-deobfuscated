/- Reading edition
Computes the volume of complex balls as (πr²)ⁿ and bounds ‖f‖²·r²ⁿ at a section point by
C·exp φ when φ oscillates boundedly over the ball.
-/

import P.GeometricBounds.M.MassAsIntegralOverSections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace OscillationEstimates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

private theorem volume_complex_ball (ξ : ComplexVec n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem section_value_bound_of_oscillation (hAnalyticInput12 : HyperbolicInputs) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.bergmanSpaceWithPotential φ) (M : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ ξ r σ, 0 < r → U.IsLocalSection (ball ξ r) σ → (∀ ζ ∈ ball ξ r, φ (σ ζ) ≤ φ (σ ξ) + M) →
      ‖f (σ ξ)‖ ^ 2 * r ^ (2 * n) ≤ C * Real.exp (φ (σ ξ)) := by
  obtain ⟨hh, -, hm⟩ := hf
  set m := U.mass2 fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))
  refine ⟨Real.exp M * m.toReal / Real.pi ^ n, by positivity, fun ξ r σ hr hσ hφ => ?_⟩
  have h1 := (hAnalyticInput12.holomorphicDiscAlgebra n (ball ξ r) isOpen_ball).1 (f ∘ σ) (hh _ _ hσ) |>.2 ξ r hr subset_rfl
  have h2 : ∫⁻ z in ball ξ r, ENNReal.ofReal (‖(f ∘ σ) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ (σ ξ) + M)) * m := by
    refine le_trans ?_ (mul_le_mul_right (lintegral_section_le_mass measurableSet_ball hσ.2.2 _) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [hφ z hz]))
  rw [volume_complex_ball ξ hr, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_toReal hm.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.exp_add, mul_pow, ← pow_mul] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simp only [Function.comp_apply] at h3
  linarith

end OscillationEstimates

end ArithmeticCore.MilnorWood2.ChartCover2
