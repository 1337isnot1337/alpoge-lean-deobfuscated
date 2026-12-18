/- Reading edition
For `1 ≤ Support2.x`, `ν`, and `τ`, the integral from `0` to `Real.log Support2.x` of the
square of `shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u`
times `Real.exp (-u)` is at most
`(Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η))`.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileNat bound5 upperExponent : ℕ}

theorem integral_firstVariable_sq_le (hx : 1 ≤ Support2.x) (ν : Fin Support2.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log Support2.x,
        shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ^ 2 * Real.exp (-u) ≤
      (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) := by
  have hx0 : 0 < Support2.x := by linarith
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx
  have hStartEtaNonneg : 0 ≤ (Support2.start ν : ℝ) * Support2.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hBelowStart : ∀ u, u < (Support2.start ν : ℝ) * Support2.η →
      shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u = 0 := by
    intro u hu
    simp [shiftedStepFunction, not_le.mpr hu]
  have hSqLe : ∀ u, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ^ 2 ≤ (Support2.num ν : ℝ) ^ 2 := by
    intro u
    simp only [shiftedStepFunction]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Support2.psi_le_num ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log Support2.x, f u ≤ (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) from
    H (fun u => shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have hZeroBelow : ∀ u, u < (Support2.start ν : ℝ) * Support2.η → f u = 0 := by
    intro u hu
    rw [hfe, hBelowStart u hu]
    ring
  have hfb : ∀ u, f u ≤ (Support2.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (hSqLe u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log Support2.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((Support2.start ν : ℝ) * Support2.η) (Real.log Support2.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((Support2.start ν : ℝ) * Support2.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hStartEtaNonneg, Set.uIcc_of_le hLogXNonneg]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((Support2.start ν : ℝ) * Support2.η) (Real.log Support2.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le hLogXNonneg]
        exact Set.Icc_subset_Icc hStartEtaNonneg le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((Support2.start ν : ℝ) * Support2.η), f u ≤
        ∫ u in (0 : ℝ)..((Support2.start ν : ℝ) * Support2.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hStartEtaNonneg h1 intervalIntegrable_const
        (fun u hu => (hZeroBelow u hu.2).le)
    have B : ∫ u in ((Support2.start ν : ℝ) * Support2.η)..Real.log Support2.x, f u ≤
        ∫ u in ((Support2.start ν : ℝ) * Support2.η)..Real.log Support2.x, (Support2.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (Support2.num ν : ℝ) ^ 2 * Real.exp (-Real.log Support2.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log Support2.x, f u ≤ ∫ u in (0 : ℝ)..Real.log Support2.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hLogXNonneg hf intervalIntegrable_const
        (fun u hu => (hZeroBelow u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end ZetaTheory.CorrelationBound
