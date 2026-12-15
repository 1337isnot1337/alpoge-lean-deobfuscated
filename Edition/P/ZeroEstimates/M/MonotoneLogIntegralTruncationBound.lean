/- Reading edition
Bounds the logarithmic integral of a monotone dominated function on a scaled interval by
truncated integrals over two adjacent subintervals minus a logarithmic penalty and
boundary error terms.
-/

module
public import Mathlib

@[expose] public section

namespace ZeroEstimates

open MeasureTheory

theorem monotone_log_integral_trunc_le {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (hErrorNonneg19 : ∀ μ, 0 ≤ f μ) (hFLeN : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (hZeroBelow2 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (hDegPos2 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (hBeta11 : β ≤ H) (hh : 0 < h) (hSmallLeH : h ≤ H) (hP : 2 ≤ P) (hRatioLe14 : 4 * H / P ≤ h) (hTheta13 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have hHPos : 0 < H := lt_of_lt_of_le hh hSmallLeH
  have hNNonneg : 0 ≤ n := (hErrorNonneg19 0).trans (hFLeN 0)
  have hThetaLogRatioNonneg : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg hTheta13 (Real.log_nonneg ((one_le_div hβ).2 hBeta11))
  set a := H / P with hAEq6
  set b := 4 * h / P with hbDef2
  have ha0 : 0 < a := div_pos hHPos hP0
  have hBPos : 0 < b := div_pos (by linarith) hP0
  have hFourALeSmallH : 4 * a ≤ h := by
    have := hRatioLe14
    rw [mul_div_assoc] at this
    exact this
  have hALeSmallH : a ≤ h := by linarith
  have hALeLargeH : a ≤ H := le_trans hALeSmallH hSmallLeH
  have hFourLeP : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 hRatioLe14
    nlinarith [mul_le_mul_of_nonneg_right hSmallLeH hP0.le]
  have hBLeSmallH : b ≤ h := by
    rw [hbDef2, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [hbDef2]; ring
  have hDeBounds : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => hDegPos2 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have hDeDivLeN : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(hDeBounds μ h1 h2).2, hFLeN μ]
  have absHeight_nonneg : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (hDeBounds μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (hDeBounds a ha0 hALeLargeH).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (absHeight_nonneg μ hμ.1 hμ.2)]
      exact hDeDivLeN μ hμ.1 hμ.2
  have hDeDivIntegrable : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv hWitness => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu hWitness))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := hBPos.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (hErrorNonneg19 μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, hFLeN μ]
  have hMinDivIntegrable : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv hWitness => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu hWitness))
  have hConstDivIntegrable : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have hIntegralConstDiv : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le hBLeSmallH,
    ← intervalIntegral.integral_of_le hSmallLeH]
  rcases hs with hsB | ⟨hEqZero2, hSizeAux9⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (hDeBounds μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← hIntegralConstDiv s h H hh hSmallLeH]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le hSmallLeH] at hμ
      have h1 := hsμ μ (hALeSmallH.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have period_inclusion_partition_unity := intervalIntegral.integral_add_adjacent_intervals
        (hDeDivIntegrable 0 b le_rfl hBPos.le (hba.trans hALeLargeH)) (hDeDivIntegrable b a hBPos.le hba hALeLargeH)
      have hIntegralAdjacent := intervalIntegral.integral_add_adjacent_intervals
        (hMinDivIntegrable b a le_rfl hba hALeSmallH) (hMinDivIntegrable a h hba hALeSmallH le_rfl)
      have hIntegralBound15 : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo hBPos.le (hDeDivIntegrable 0 b le_rfl hBPos.le (hba.trans hALeLargeH))
          intervalIntegrable_const fun μ hμ => hDeDivLeN μ hμ.1 (hμ.2.le.trans (hba.trans hALeLargeH))
      have le_sq_of_divisible_integral_ratio : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (hDeDivIntegrable b a hBPos.le hba hALeLargeH) (hMinDivIntegrable b a le_rfl hba hALeSmallH)
          fun μ hμ => by
            have h0 : 0 < μ := hBPos.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (hDeBounds μ h0 (hμ.2.le.trans hALeLargeH)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have hIntegralLe : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hALeSmallH (hConstDivIntegrable s a h ha0 hALeSmallH) (hMinDivIntegrable a h hba hALeSmallH le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans hSmallLeH)) le_rfl) (ha0.trans hμ.1).le
      have hLogBound28 : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos hHPos hh).ne']
        congr 1
        rw [hAEq6]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [hIntegralConstDiv s a h ha0 hALeSmallH] at hIntegralLe
      nlinarith [period_inclusion_partition_unity, hIntegralAdjacent, hIntegralBound15, le_sq_of_divisible_integral_ratio, hIntegralLe, h3, hLogBound28, hc, hnb, hThetaLogRatioNonneg]
    · have hIntegralBound15 : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (hDeDivIntegrable 0 a le_rfl ha0.le hALeLargeH)
          intervalIntegrable_const fun μ hμ => hDeDivLeN μ hμ.1 (hμ.2.le.trans hALeLargeH)
      have hIntegralLe : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hBLeSmallH (hConstDivIntegrable s b h hBPos hBLeSmallH) (hMinDivIntegrable b h le_rfl hBLeSmallH le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans hSmallLeH)) le_rfl) (hBPos.trans hμ.1).le
      rw [hIntegralConstDiv s b h hBPos hBLeSmallH] at hIntegralLe
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have hSLeNA : s ≤ n * a := by
        rw [hsB]; nlinarith [(hDeBounds a ha0 hALeLargeH).2, hFLeN a]
      have hLogBound28 : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh hBPos).ne' (div_pos hHPos hh).ne',
          ← Real.log_div hP0.ne' (div_pos hBPos ha0).ne']
        congr 1
        rw [hAEq6, hbDef2]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have hSLogLeNALog : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right hSLeNA hlb
      have hNALogLeLinear : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hBPos ha0)) (mul_nonneg hNNonneg ha0.le)
      have hNALinearEqDiff : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have hLogSumEqDiff : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, hLogBound28, mul_sub]
      nlinarith [hIntegralBound15, hIntegralLe, h3, hc, hnb, hThetaLogRatioNonneg, hSLogLeNALog, hNALogLeLinear, hNALinearEqDiff, hLogSumEqDiff]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg hBLeSmallH fun μ hμ => by
        have h0 : 0 < μ := hBPos.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (hErrorNonneg19 μ)) hs0) h0.le
    have hMinDivIntegralNonneg : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg hSmallLeH fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have hInitialIntegralNonpos : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua hULeBeta
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (hDeDivIntegrable 0 u le_rfl hu (hua.trans hALeLargeH))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (hDeBounds μ h0 (hμ.2.le.trans (hua.trans hALeLargeH))).2
                rw [hZeroBelow2 μ (hμ.2.trans_le hULeBeta), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with hALeBeta | hBeta3
      · exact (hInitialIntegralNonpos a ha0.le le_rfl hALeBeta).trans hThetaLogRatioNonneg
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (hDeDivIntegrable 0 β le_rfl hβ.le (hBeta3.le.trans hALeLargeH)) (hDeDivIntegrable β a hβ.le hBeta3.le hALeLargeH)
        have hDeIntegralLeThetaIntegral : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo hBeta3.le (hDeDivIntegrable β a hβ.le hBeta3.le hALeLargeH)
            (hConstDivIntegrable ϑ β a hβ hBeta3.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans hSizeAux9) (hβ.trans hμ.1).le
        rw [hIntegralConstDiv ϑ β a hβ hBeta3.le] at hDeIntegralLeThetaIntegral
        have hLogBound28 : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right hALeLargeH hβ.le)
        nlinarith [hInitialIntegralNonpos β hβ.le hBeta3.le le_rfl, split, hDeIntegralLeThetaIntegral, mul_le_mul_of_nonneg_left hLogBound28 hTheta13]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNNonneg) hh.le) hP0.le
    rw [hEqZero2, zero_mul, sub_zero]
    rw [hEqZero2] at hR1 hMinDivIntegralNonneg
    linarith

end ZeroEstimates
