/- Reading edition
Combines measurability, uniform, L1 error, and bounded-variation estimates for the
difference between a piecewise-constant step average and the oscillatory target function
on [0, T], alongside basic bounds for the target.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import P.Zeta.T.TargetAndStepApproximationBasics
public import P.Zeta.S.StepApproximationL1ErrorBound
public import P.Zeta.S.StepApproximationVariationBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem stepApprox_sub_target_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (hDeltaPos7 : 0 < Δ) (hDeltaLe13 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + logScaleBound u0 T) ∧
      BoundedVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + logScaleBound u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have hUZeroPos : 0 < u0 := by linarith
  have hM : 0 ≤ logScaleBound u0 T :=
    mul_nonneg hUZeroPos.le (Real.log_nonneg (by have := div_nonneg hT hUZeroPos.le; linarith))
  have hV := StepApproxVariation.eVariationOn_stepApprox_sub_target_le (γ := γ) hψ hu0 hDeltaPos7 hDeltaLe13 hRT hTR τ
  refine ⟨(TargetBounds.measurable_stepApprox γ ψ u0 T Δ R τ).sub
      (TargetBounds.measurable_target γ ψ u0 T τ), fun u => ?_,
    StepApproxL1Error.integral_abs_stepApprox_sub_target_le (γ := γ) hψ hu0 hDeltaPos7 hDeltaLe13 hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := TargetBounds.stepApprox_bounds (γ := γ) hψ hUZeroPos T hDeltaPos7 R τ u
  obtain ⟨h3, -, h4⟩ := TargetBounds.target_nonneg_and_upper_bounds (γ := γ) hψ hUZeroPos T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem target_measurable_bounds_support_integral {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * logScaleBound u0 T := by
  refine ⟨TargetBounds.measurable_target γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := TargetBounds.target_nonneg_and_upper_bounds (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (TargetBounds.intervalIntegrable_target (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (TargetBounds.target_nonneg_and_upper_bounds (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have hIntegralTwoMul : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * logScaleBound u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold logScaleBound
      congr 2
      field_simp
    linarith

end ZetaTheory.TargetApprox
