/- Reading edition
Combines bounds on sums over fibers with local and asymptotic growth estimates to
establish finiteness or divergence of the squared differential norm.
-/

import P.GeometricBounds.C.ComplexPlanePowerIntegrability
import P.GeometricBounds.I.InverseSquareIntegralDivergence
import P.GeometricBounds.F.FiberEvaluationIndependence

noncomputable section

open Set Filter Topology Polynomial Bornology
open scoped LaurentSeries ENNReal

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open LaurentBasics

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

private theorem sq_le_of_scaled_pow_le {t u C s : ℝ} {N : ℕ} (hN : 0 < N) (ht : 0 < t) (hu : 0 ≤ u)
    (h : (t * u) ^ N ≤ C * t ^ s) : u ^ 2 ≤ max C 0 ^ (2 / N : ℝ) * t ^ (-(2 - s * (2 / N))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h₁ : (t * u) ^ N ≤ max C 0 * t ^ s := h.trans (by gcongr; exact le_max_left _ _)
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by positivity : (0 : ℝ) ≤ 2 / N)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hN', Real.rpow_two,
    Real.mul_rpow (le_max_right _ _) (by positivity), ← Real.rpow_mul ht.le] at h₂
  rw [neg_sub, Real.rpow_sub ht, Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_pow, mul_comm u]
  exact h₂

private theorem fiber_tsum_le_of_uniform_bound (hb : IsPolyBasis φ b) {T : ℂ} {M : ℝ} (h : ∀ x ∈ periodPoints2 φ T, ‖x a / D.eval T‖ ^ 2 ≤ M) :
    ∑' x : periodPoints2 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 ≤ ENNReal.ofReal (k * M) := by
  have hk : (periodPoints2 φ T).encard ≤ k := by
    rw [← (hb.periodPoints_finite T).cast_ncard_eq]
    exact_mod_cast hb.fiber_ncard_le_basis_size T
  calc _ ≤ ∑' _ : periodPoints2 φ T, ENNReal.ofReal M := ENNReal.tsum_le_tsum fun x => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h x.1 x.2)
    _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal M := by
        rw [ENNReal.tsum_set_const]
        gcongr
        exact_mod_cast hk
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

private theorem fiber_tsum_ge_of_one_term {T w : ℂ} {c : ℝ} (hc : 0 < c) (h : ∃ x ∈ periodPoints2 φ T, c ≤ ‖w * (x a / D.eval T)‖) :
    ENNReal.ofReal (c ^ 2 / ‖w‖ ^ 2) ≤ ∑' x : periodPoints2 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 := by
  obtain ⟨x, hx, h⟩ := h
  refine le_trans ?_ (ENNReal.le_tsum (⟨x, hx⟩ : periodPoints2 φ T))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← div_pow]
  rw [norm_mul] at h
  gcongr
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (h.trans_eq (mul_comm _ _))

theorem norm_sq_lt_top_of_growth_bounds (hb : IsPolyBasis φ b)
    (h₀ : ∀ β : ℂ, ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in 𝓝[≠] β, ∀ x ∈ periodPoints2 φ T,
      ‖(T - β) * (x a / D.eval T)‖ ^ N ≤ C * ‖T - β‖)
    (h₁ : ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in cobounded ℂ, ∀ x ∈ periodPoints2 φ T, ‖T * (x a / D.eval T)‖ ^ N * ‖T‖ ≤ C) :
    differentialNormSq φ a D < ⊤ := by
  refine lintegral_lt_top_of_power_bounds (fun β => ?_) ?_
  · obtain ⟨N, C, hN, h⟩ := h₀ β
    refine ⟨k * max C 0 ^ (2 / N : ℝ), 2 - 1 * (2 / N), sub_lt_self _ (by positivity), ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with T h hT
    rw [mul_assoc]
    refine fiber_tsum_le_of_uniform_bound hb fun x hx => sq_le_of_scaled_pow_le hN (norm_pos_iff.2 (sub_ne_zero.2 hT)) (norm_nonneg _) ?_
    rw [Real.rpow_one, ← norm_mul]
    exact h x hx
  · obtain ⟨N, C, hN, h⟩ := h₁
    have hN' : (0 : ℝ) < 2 / N := by positivity
    refine ⟨k * max C 0 ^ (2 / N : ℝ), 2 - -1 * (2 / N), by linarith, ?_⟩
    filter_upwards [h, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with T h hT
    rw [mul_assoc]
    refine fiber_tsum_le_of_uniform_bound hb fun x hx => sq_le_of_scaled_pow_le hN hT (norm_nonneg _) ?_
    rw [Real.rpow_neg_one, ← norm_mul, ← div_eq_mul_inv, le_div_iff₀ hT]
    exact h x hx

theorem norm_sq_eq_top_of_local_lower_bound {β : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in 𝓝[≠] β, ∃ x ∈ periodPoints2 φ T, c ≤ ‖(T - β) * (x a / D.eval T)‖) : differentialNormSq φ a D = ⊤ :=
  lintegral_eq_top_of_local_inv_sq (pow_pos hc 2) (h.mono fun _ => fiber_tsum_ge_of_one_term hc)

theorem norm_sq_eq_top_of_infty_lower_bound {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in cobounded ℂ, ∃ x ∈ periodPoints2 φ T, c ≤ ‖T * (x a / D.eval T)‖) : differentialNormSq φ a D = ⊤ :=
  lintegral_eq_top_of_infty_inv_sq (pow_pos hc 2) (h.mono fun _ => fiber_tsum_ge_of_one_term hc)

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
