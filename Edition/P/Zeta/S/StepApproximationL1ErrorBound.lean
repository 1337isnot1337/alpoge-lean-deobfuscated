/- Reading edition
Bounds the L1 distance on [0, T] between the piecewise-constant bin average and the
oscillatory target function by 8(1 + |γ|)Δ times one plus the logarithmic scale integral.
-/

module

public import P.Zeta.T.TargetAndStepApproximationBasics
public import P.Zeta.T.TelescopingRiemannSumBounds

@[expose] public section

namespace ZetaTheory.TargetApprox.StepApproxL1Error

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem integral_abs_stepApprox_sub_target_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (hDeltaPos7 : 0 < Δ) (hDeltaLe13 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    ∫ u in (0 : ℝ)..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
      8 * (1 + |γ|) * Δ * (1 + logScaleBound u0 T) := by
  have hU0Pos : 0 < u0 := by linarith
  have hTNonneg : 0 ≤ T := le_trans (by positivity) hRT
  have hApproxErr : ∀ u, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4 := by
    intro u
    obtain ⟨hS0, hS2⟩ := TargetBounds.stepApprox_bounds hψ hU0Pos T hDeltaPos7 R τ u
    obtain ⟨hLower29, -, hf2⟩ := TargetBounds.target_nonneg_and_upper_bounds hψ hU0Pos T τ u
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun
      (continuous_abs.measurable.comp ((TargetBounds.measurable_stepApprox γ ψ u0 T Δ R τ).sub
        (TargetBounds.measurable_target γ ψ u0 T τ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (hApproxErr u).trans (le_abs_self _)
  have hsplit : (∫ u in (0 : ℝ)..(R : ℝ) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) +
      (∫ u in (R : ℝ) * Δ..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have hSumIntegral : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..(R : ℝ) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun u => |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R)
      (fun k _ => hint _ _)
    simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using h
  have hcell : ∀ r ∈ Finset.range R,
      (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
        (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
    intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr'
    have hUpperLeT : ((r : ℝ) + 1) * Δ ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right hrR hDeltaPos7.le) hRT
    calc (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hle (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          rw [TargetBounds.stepApprox_eq_bin_avg γ ψ u0 T hDeltaPos7 hr' τ hu.1.le hu.2]
          exact TargetBounds.abs_bin_avg_sub_target_le hψ hu0 hDeltaPos7 hUpperLeT τ hu.1.le hu.2.le
      _ = (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hM : 0 ≤ logScaleBound u0 T := by
    simp only [logScaleBound]
    exact mul_nonneg hU0Pos.le (Real.log_nonneg (by
      have := div_nonneg hTNonneg hU0Pos.le
      linarith))
  have hsum : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
      (2 + |γ|) * Δ * (Δ + logScaleBound u0 T) := by
    calc ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∑ r ∈ Finset.range R, (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) :=
          Finset.sum_le_sum hcell
      _ = (2 + |γ|) * Δ * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 + |γ|) * Δ * (Δ + logScaleBound u0 T) := by
          have hc : 0 ≤ (2 + |γ|) * Δ := mul_nonneg (by positivity) hDeltaPos7.le
          exact mul_le_mul_of_nonneg_left (sum_mul_reciprocal_decay_le hU0Pos hDeltaPos7 hTNonneg (by linarith)) hc
  have htail : (∫ u in (R : ℝ) * Δ..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ 2 * (2 * Δ) := by
    calc (∫ u in (R : ℝ) * Δ..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ ∫ u in (R : ℝ) * Δ..T, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hRT (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          have hz : targetBinAvg γ ψ u0 T Δ R τ u = 0 :=
            TargetBounds.stepApprox_eq_zero_outside γ ψ u0 T Δ R τ (fun r hr h => by
              have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
              have := mul_le_mul_of_nonneg_right hrR hDeltaPos7.le
              linarith [hu.1, h.2])
          obtain ⟨hLower29, -, hf2⟩ := TargetBounds.target_nonneg_and_upper_bounds hψ hU0Pos T τ u
          rw [hz, zero_sub, abs_neg, abs_of_nonneg hLower29]
          exact hf2
      _ = (T - R * Δ) * 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (2 * Δ) := by nlinarith
  rw [← hsplit, ← hSumIntegral]
  have hg := abs_nonneg γ
  have e1 : (2 + |γ|) * (Δ + logScaleBound u0 T) ≤ 2 * (1 + |γ|) * (1 + logScaleBound u0 T) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + |γ|) (by linarith : 0 ≤ 1 - Δ),
      mul_nonneg hg (by linarith : 0 ≤ 1 + logScaleBound u0 T)]
  have e2 : (4 : ℝ) ≤ 4 * (1 + |γ|) * (1 + logScaleBound u0 T) := by
    nlinarith [mul_nonneg hg hM]
  calc (∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)) +
        (∫ u in (R : ℝ) * Δ..T, |targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
      ≤ (2 + |γ|) * Δ * (Δ + logScaleBound u0 T) + 2 * (2 * Δ) := add_le_add hsum htail
    _ = Δ * ((2 + |γ|) * (Δ + logScaleBound u0 T) + 4) := by ring
    _ ≤ Δ * (2 * (1 + |γ|) * (1 + logScaleBound u0 T) + 4 * (1 + |γ|) * (1 + logScaleBound u0 T)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hDeltaPos7.le
    _ ≤ 8 * (1 + |γ|) * Δ * (1 + logScaleBound u0 T) := by
        nlinarith [mul_nonneg hDeltaPos7.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + |γ|)
          (by linarith : 0 ≤ 1 + logScaleBound u0 T))]

end ZetaTheory.TargetApprox.StepApproxL1Error
