/- Reading edition
Establishes the explicit formula, measurability, interval integrability, and local
Lipschitz bound for the oscillatory target function, together with measurability, uniform
bounds, bin-average evaluation, and pointwise approximation error for its step average.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace ZetaTheory.TargetApprox.TargetBounds

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem target_eq_of_mem_Icc (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (huLeT : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, huLeT⟩]

theorem measurable_target (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem target_nonneg_and_upper_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have hAbsReLeOne : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (hAbsReLeOne u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem intervalIntegrable_target {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (measurable_target γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := target_nonneg_and_upper_bounds hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem abs_target_sub_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (huLeT : u ≤ T) (hav : a ≤ v) (hvLeT : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have hAbsReLeOne : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have huZeroPos : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have hWitness : 0 ≤ v := ha.trans hav
  rw [target_eq_of_mem_Icc γ ψ u0 T τ hu huLeT, target_eq_of_mem_Icc γ ψ u0 T τ hWitness hvLeT]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set baseRatio := u0 / (u0 + a) with hba
  set realPhaseU := (ψ τ * cexp (γ * u * I)).re with hgu
  set realPhaseV := (ψ τ * cexp (γ * v * I)).re with hgEq
  have huBounds := abs_le.mp (hAbsReLeOne u)
  have hBaseRatioNonneg : 0 ≤ baseRatio := div_nonneg huZeroPos.le (by linarith)
  have hbvNonneg : 0 ≤ bv := div_nonneg huZeroPos.le (by linarith)
  have hbDiffBound : |bu - bv| ≤ baseRatio * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos huZeroPos, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ baseRatio * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |realPhaseU - realPhaseV| ≤ |γ| * |u - v| := by
    have e : realPhaseU - realPhaseV = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, hgEq, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have hExpDiffLe : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
      have e2 : cexp (γ * u * I) - cexp (γ * v * I) =
          cexp (γ * v * I) * (cexp (I * ((γ * (u - v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e2, norm_mul, show (γ : ℂ) * v * I = ((γ * v : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
    calc ‖ψ τ‖ * ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ 1 * (|γ| * |u - v|) :=
          mul_le_mul (hψ τ) hExpDiffLe (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have hbvUpper : bv ≤ baseRatio := div_le_div_of_nonneg_left huZeroPos.le (by linarith) (by linarith)
  have h1 : |1 + realPhaseU| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + realPhaseU) - bv * (1 + realPhaseV) = (bu - bv) * (1 + realPhaseU) + bv * (realPhaseU - realPhaseV) := by ring
  rw [e]
  calc |(bu - bv) * (1 + realPhaseU) + bv * (realPhaseU - realPhaseV)| ≤ |bu - bv| * |1 + realPhaseU| + bv * |realPhaseU - realPhaseV| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hbvNonneg]
    _ ≤ (baseRatio * |u - v|) * 2 + baseRatio * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul hbDiffBound h1 (abs_nonneg _) (by positivity))
          (mul_le_mul hbvUpper hguv (abs_nonneg _) hBaseRatioNonneg)
    _ = (2 + |γ|) * baseRatio * |u - v| := by ring

theorem measurable_stepApprox (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (targetBinAvg γ ψ u0 T Δ R τ) := by
  unfold targetBinAvg
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem stepApprox_eq_bin_avg (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (hDeltaPos7 : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    targetBinAvg γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold targetBinAvg
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ hRPrimeNe
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hRPrimeNe
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hDeltaPos7.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hDeltaPos7.le
      linarith
    have hRPrimeLtRSucc : r' < r + 1 := by exact_mod_cast a1
    have hRLtRPrimeSucc : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem stepApprox_eq_zero_outside (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    targetBinAvg γ ψ u0 T Δ R τ u = 0 := by
  unfold targetBinAvg
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem bin_avg_target_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (hDeltaPos7 : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := intervalIntegrable_target (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (target_nonneg_and_upper_bounds hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (target_nonneg_and_upper_bounds hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 hDeltaPos7.le, (div_le_iff₀ hDeltaPos7).mpr ?_⟩
  nlinarith

theorem stepApprox_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (hDeltaPos7 : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ targetBinAvg γ ψ u0 T Δ R τ u ∧ targetBinAvg γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [stepApprox_eq_bin_avg γ ψ u0 T hDeltaPos7 hr τ h1 h2]
    exact bin_avg_target_bounds hψ hu0 T hDeltaPos7 r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [stepApprox_eq_zero_outside γ ψ u0 T Δ R τ h']
    norm_num

theorem abs_bin_avg_sub_target_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (hDeltaPos7 : 0 < Δ) {r : ℕ} (hRightEndpointLeT : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have huZeroPos : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hRatioNonneg : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg huZeroPos.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set intervalIntegral2 := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with hIndicator
  have hI := intervalIntegrable_target (γ := γ) hψ huZeroPos T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v hWitness
    rw [Set.uIoc_of_le hle] at hWitness
    rw [Real.norm_eq_abs]
    refine (abs_target_sub_le hψ hu0 hr0 hWitness.1.le (hWitness.2.trans hRightEndpointLeT) hu1 (hu2.trans hRightEndpointLeT) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hRatioNonneg)
    rw [abs_le]
    constructor <;> nlinarith [hWitness.1, hWitness.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have hIntervalLength : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [hIntervalLength, Real.norm_eq_abs, abs_of_pos hDeltaPos7] at hn
  have e : intervalIntegral2 / Δ - target γ ψ u0 T τ u = (intervalIntegral2 - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos hDeltaPos7, div_le_iff₀ hDeltaPos7]
  calc |intervalIntegral2 - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end ZetaTheory.TargetApprox.TargetBounds
