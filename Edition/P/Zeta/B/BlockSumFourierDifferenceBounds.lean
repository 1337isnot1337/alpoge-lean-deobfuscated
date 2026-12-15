/- Reading edition
Establishes uniform and 1/|t| decay bounds on the finite-interval Fourier integral of the
difference between a weighted sum of localized bounded-variation block functions and the
piecewise-constant step approximation.
-/

module

public import P.Zeta.S.StepApproximationTargetError
public import P.Zeta.F.FourierIntegralVariationBounds
public import P.Zeta.T.TelescopingRiemannSumBounds
public import P.Zeta.V.VariationAndScalingLemmas
public import P.Zeta.B.BinIntegralAndEvaluationIdentities

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem fourier_blockSum_sub_stepApprox_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (hDeltaPos7 : 0 < Δ) (hDeltaLe13 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ logScaleBound u0 T)
    (h : ℕ → ℝ → ℝ) (c level2 : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (hMeas9 : ∀ r : ℕ, Measurable (h r)) (hRange18 : ∀ r u, 0 ≤ h r u ∧ h r u ≤ level2 r)
    (hSupportH2 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (hVariationLe : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * level2 r))
    (hIntegralBound3 : ∀ r : ℕ, level2 r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (hWeightedBound : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖truncFourier T (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * logScaleBound u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖truncFourier T (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * logScaleBound u0 T / |t|) := by
  have hDeltaLeOne : Δ ≤ 1 := by linarith
  have hU0Pos : 0 < u0 := by linarith
  have hTNonneg : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, hTargetContinuous, hto, hStepInclusion⟩ := target_measurable_bounds_support_integral hψ (γ := γ) hU0Pos hTNonneg τ
  have hGridMono : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have hGridSucc : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have hTargetAbsLe : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (hTargetContinuous u).1]
    have h1 := (hTargetContinuous u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have hTargetIntervalIntegrable : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    interval_integrable_of_measurable_abs_le htm hTargetAbsLe
  have hStepIntegralNonneg : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (hGridMono r) (fun u _ => (hTargetContinuous u).1)
  have hStepIntegralLe : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (hGridMono r) (hTargetIntervalIntegrable _ _) intervalIntegrable_const ?_
          intro u hu
          refine (hTargetContinuous u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left hU0Pos.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hRatioLeOne : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have hRatioNonneg : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have hSumStepIntegralsLe : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * logScaleBound u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => hTargetIntervalIntegrable _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ hStepInclusion
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (hTargetContinuous u).1) (hTargetIntervalIntegrable _ _)
  have hCoeffMulLeRatio : ∀ r : ℕ, r < R → c r * level2 r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (hIntegralBound3 r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := hStepIntegralLe r
    have h3 : c r * level2 r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 hDeltaPos7
  have hCoeffMulDeltaBound : ∀ r : ℕ, r < R → c r * level2 r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (hIntegralBound3 r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (hRange18 r u).1,
      (mul_le_mul_of_nonneg_left (hRange18 r u).2 (hc0 r)).trans (hCoeffMulLeRatio r hr)⟩
  have hStepSumNonneg : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (hRange18 r u).1
  have hGridCover : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 hULtRDelta
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ hDeltaPos7).2 hULtRDelta)
    · exact (le_div_iff₀ hDeltaPos7).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ hDeltaPos7] at this
      linarith
  have hStepSumLeSixteen : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := hGridCover u hu.1 hu.2
      rw [sum_disjoint_bin_eq_single hDeltaPos7 hr h c hSupportH2 h1 h2]
      linarith [(hch r hr u).2, hRatioLeOne r]
    · rw [sum_disjoint_bin_eq_zero_outside hDeltaPos7 h c hSupportH2 (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have hStepSumZeroBeyond : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    sum_disjoint_bin_eq_zero_outside hDeltaPos7 h c hSupportH2 (Or.inr hu)
  have hStepSumMeasurable : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (hMeas9 r)
  have hAbsStepSumLeSixteen : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (hStepSumNonneg u)]
    exact hStepSumLeSixteen u
  have hApproxAbsLe : ∀ u, |targetBinAvg γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := hGridCover u hu.1 hu.2
      rw [targetBinAvg_eq_on_bin hDeltaPos7 hr τ h1 (by rw [hGridSucc]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (hStepIntegralNonneg r) hDeltaPos7.le), div_le_iff₀ hDeltaPos7]
      nlinarith [hStepIntegralLe r, hRatioLeOne r]
    · rw [targetBinAvg_eq_zero_outside hDeltaPos7 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have hApproxMeasurable : Measurable (targetBinAvg γ ψ u0 T Δ R τ) := by
    unfold targetBinAvg
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have hStepSumVariationLe : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * logScaleBound u0 T) := by
    refine (eVariationOn_finset_sum_le _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (eVariationOn_const_mul_le _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * level2 r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (hVariationLe r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ hDeltaPos7]
          nlinarith [hCoeffMulDeltaBound r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (hStepIntegralNonneg r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * logScaleBound u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * logScaleBound u0 T) ≤ 64 * (1 / Δ) * logScaleBound u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left hSumStepIntegralsLe (by positivity)) this
  have hApproxVariationLe : eVariationOn (targetBinAvg γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * logScaleBound u0 T) := by
    unfold targetBinAvg
    refine (eVariationOn_finset_sum_le _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => eVariationOn_indicator_Ico_le (div_nonneg (hStepIntegralNonneg r) hDeltaPos7.le) (hGridMono r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (hStepIntegralNonneg r) hDeltaPos7.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * logScaleBound u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * logScaleBound u0 T) = 4 * (1 / Δ) * logScaleBound u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hSumStepIntegralsLe (by positivity)
  have hSumBV : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hStepSumVariationLe
  refine ⟨hStepSumMeasurable, hSumBV, ?_, fun u => ⟨hStepSumNonneg u, hStepSumLeSixteen u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact sum_disjoint_bin_eq_zero_outside hDeltaPos7 h c hSupportH2 (Or.inl hu)
    · exact hStepSumZeroBeyond u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      interval_integrable_of_measurable_abs_le (hStepSumMeasurable.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [hStepSumNonneg u, hStepSumLeSixteen u]
    rw [intervalIntegral_eq_sum_bins hDeltaPos7 hRT hsq (fun u hu _ => by rw [hStepSumZeroBeyond u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [intervalIntegral_congr_Ioo (hGridMono r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [sum_disjoint_bin_eq_single hDeltaPos7 (Finset.mem_range.1 hr) h c hSupportH2 hu.1.le (by rw [← hGridSucc]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (hGridMono r) ?_ intervalIntegrable_const ?_
                · exact interval_integrable_of_measurable_abs_le ((measurable_const.mul (hMeas9 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact sum_inv_sq_step_le hU0Pos hDeltaPos7 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have hDiffIntegrable : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) volume a b :=
      interval_integrable_of_measurable_abs_le (hStepSumMeasurable.sub hApproxMeasurable) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (targetBinAvg γ ψ u0 T Δ R τ u)
        linarith [hAbsStepSumLeSixteen u, hApproxAbsLe u]
    refine (norm_fourierIntegral_le_l1 hTNonneg (hDiffIntegrable 0 T) t).trans ?_
    have hAbsDiffIntegrable : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        targetBinAvg γ ψ u0 T Δ R τ u|) volume a b := fun a b => (hDiffIntegrable a b).abs
    rw [intervalIntegral_eq_sum_bins hDeltaPos7 hRT hAbsDiffIntegrable (fun u hu _ => by
      rw [hStepSumZeroBeyond u hu, targetBinAvg_eq_zero_outside hDeltaPos7 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [intervalIntegral_congr_Ioo (hGridMono r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [sum_disjoint_bin_eq_single hDeltaPos7 hr' h c hSupportH2 hu.1.le (by rw [← hGridSucc]; exact hu.2),
              targetBinAvg_eq_on_bin hDeltaPos7 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', hGridSucc]
          have := mul_le_mul_of_nonneg_left (hWeightedBound r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * logScaleBound u0 T) := by gcongr
      _ = 128 * (1 / Δ) * logScaleBound u0 T * β := by ring
  ·
    intro t ht
    have hDiffVariation : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * logScaleBound u0 T) := by
      refine (eVariationOn_sub_le2 _ _ _).trans ?_
      refine (add_le_add hStepSumVariationLe hApproxVariationLe).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDiffVariation
    have hAbsDiffLeEighteen : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (targetBinAvg γ ψ u0 T Δ R τ u)
        linarith [hAbsStepSumLeSixteen u, hApproxAbsLe u]
    refine (norm_fourierIntegral_le_bv_div hTNonneg (hStepSumMeasurable.sub hApproxMeasurable) hbv hAbsDiffLeEighteen ht).trans ?_
    have hDiffVariationRealLe : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * logScaleBound u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hDiffVariation
    have hmM : 1 ≤ (1 / Δ) * logScaleBound u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ hDeltaPos7]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * logScaleBound u0 T = 208 * ((1 / Δ) * logScaleBound u0 T) := by ring
    have e2 : 68 * (1 / Δ) * logScaleBound u0 T = 68 * ((1 / Δ) * logScaleBound u0 T) := by ring
    rw [e1]
    rw [e2] at hDiffVariationRealLe
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - targetBinAvg γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * logScaleBound u0 T)
    linarith

end ZetaTheory.TargetApprox
