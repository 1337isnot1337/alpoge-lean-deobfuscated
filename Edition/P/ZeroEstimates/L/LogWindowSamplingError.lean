/- Reading edition
Compares normalized sums of rescaled functions with logarithmic window weights, bounds the
discrepancy by 550h/η, and localizes it to an enlarged interval.
-/

module
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ShavedTentBounds

private theorem log_floor_exp_bounds {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) :
    β * Real.exp ((⌊Real.log (μ / β) / h⌋ : ℝ) * h) ≤ μ ∧
      μ < β * Real.exp (((⌊Real.log (μ / β) / h⌋ : ℝ) + 1) * h) := by
  set t := ⌊Real.log (μ / β) / h⌋
  have h1 : (t : ℝ) ≤ Real.log (μ / β) / h := Int.floor_le _
  have h2 : Real.log (μ / β) / h < (t : ℝ) + 1 := Int.lt_floor_add_one _
  have hμβ : 0 < μ / β := div_pos hμ hβ
  constructor
  · have h3 : (t : ℝ) * h ≤ Real.log (μ / β) := by rwa [le_div_iff₀ hh] at h1
    have h4 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log hμβ, le_div_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp ((t : ℝ) * h))]
  · have h3 : Real.log (μ / β) < ((t : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h2
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hμβ, div_lt_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp (((t : ℝ) + 1) * h))]

private theorem window_radius_mul_step_bounds {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    η ≤ (windowRadius η h : ℝ) * h ∧ (windowRadius η h : ℝ) * h ≤ η + h := by
  have h1 : η / h ≤ (windowRadius η h : ℝ) := Nat.le_ceil _
  have h2 : (windowRadius η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · rwa [div_le_iff₀ hh] at h1
  · have h3 : (windowRadius η h : ℝ) * h < (η / h + 1) * h := mul_lt_mul_of_pos_right h2 hh
    have h4 : (η / h + 1) * h = η + h := by field_simp
    linarith

private theorem exp_neg_le_one_sub {η : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) : Real.exp (-η) ≤ 1 - η / 4 := by
  have hpos := Real.exp_pos (-η)
  have hExpNegMulLeOne : Real.exp (-η) * (1 + η) ≤ 1 := by
    calc Real.exp (-η) * (1 + η) ≤ Real.exp (-η) * Real.exp η := by
          gcongr; linarith [Real.add_one_le_exp η]
      _ = 1 := by rw [← Real.exp_add]; simp
  by_contra hNonzero
  push Not at hNonzero
  have h1 : (1 - η / 4) * (1 + η) < Real.exp (-η) * (1 + η) := mul_lt_mul_of_pos_right hNonzero (by linarith)
  nlinarith

private theorem rescaled_eq_zero_outside_radius {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : (windowRadius η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j|) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  obtain ⟨hlo, hhi⟩ := log_floor_exp_bounds hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋
  by_contra hNonzero
  have hx := he.supp _ hNonzero
  rw [Set.mem_Ioo] at hx
  have hE : 0 < β * Real.exp ((j : ℝ) * h) := by positivity
  obtain ⟨hρ, -⟩ := window_radius_mul_step_bounds hη hh
  have hExpDiffLeRatio : Real.exp (((t : ℝ) - j) * h) ≤ μ / (β * Real.exp ((j : ℝ) * h)) := by
    rw [le_div_iff₀ hE]
    calc Real.exp (((t : ℝ) - j) * h) * (β * Real.exp ((j : ℝ) * h))
        = β * Real.exp (((t : ℝ) - j) * h + (j : ℝ) * h) := by rw [Real.exp_add]; ring
      _ = β * Real.exp ((t : ℝ) * h) := by rw [show ((t : ℝ) - j) * h + (j : ℝ) * h = (t : ℝ) * h by ring]
      _ ≤ μ := hlo
  have hRatioLtExp : μ / (β * Real.exp ((j : ℝ) * h)) < Real.exp (((t : ℝ) - j + 1) * h) := by
    rw [div_lt_iff₀ hE]
    calc μ < β * Real.exp (((t : ℝ) + 1) * h) := hhi
      _ = β * Real.exp (((t : ℝ) - j + 1) * h + (j : ℝ) * h) := by
          rw [show ((t : ℝ) - j + 1) * h + (j : ℝ) * h = ((t : ℝ) + 1) * h by ring]
      _ = Real.exp (((t : ℝ) - j + 1) * h) * (β * Real.exp ((j : ℝ) * h)) := by rw [Real.exp_add]; ring
  rcases lt_abs.mp hj with h1 | h1
  · have h2 : (windowRadius η h : ℤ) + 1 ≤ t - j := h1
    have h3 : (windowRadius η h : ℝ) + 1 ≤ (t : ℝ) - j := by exact_mod_cast h2
    have h4 : ((windowRadius η h : ℝ) + 1) * h ≤ ((t : ℝ) - j) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 := Real.add_one_le_exp (((t : ℝ) - j) * h)
    nlinarith
  · have h2 : t - j + 1 ≤ -(windowRadius η h : ℤ) := by omega
    have h3 : (t : ℝ) - j + 1 ≤ -(windowRadius η h : ℝ) := by exact_mod_cast h2
    have h4 : ((t : ℝ) - j + 1) * h ≤ -(windowRadius η h : ℝ) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 : Real.exp (((t : ℝ) - j + 1) * h) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have hEtaEstimate := exp_neg_le_one_sub hη eta_le_one_div_fifty
    linarith

private theorem sample_error_eq_zero_outside_window {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊Real.log (μ / β) / h⌋ - windowRadius η h) (⌊Real.log (μ / β) / h⌋ + windowRadius η h)) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) - sampleExp e h (⌊Real.log (μ / β) / h⌋ - j) = 0 := by
  have hRadiusLtAbsDiff : (windowRadius η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rw [lt_abs]
    omega
  rw [rescaled_eq_zero_outside_radius he hη eta_le_one_div_fifty hh hβ hμ hRadiusLtAbsDiff, sample_eq_zero_outside_radius he hη eta_le_one_div_fifty hh hRadiusLtAbsDiff, sub_zero]

private theorem log_window_weight_eq_sample_sum_div {e : ℝ → ℝ} {η h β μ : ℝ} (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    logWindowWeight e η h β j₁ j₂ μ =
      (∑ j ∈ Finset.Ico j₁ j₂, sampleExp e h (⌊Real.log (μ / β) / h⌋ - j)) / sampleSum e η h := by
  simp only [logWindowWeight, hμ, ↓reduceIte, normalizedWindowSum]

private theorem rescaled_eq_zero_of_nonpos {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsLocalizedCutoff η e) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra hNonzero
  have h1 := (he.supp _ hNonzero).1
  have h2 : μ / (β * Real.exp ((j : ℝ) * h)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ (by positivity)
  linarith

private theorem abs_sum_sample_error_le {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    |∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - sampleExp e h (⌊Real.log (μ / β) / h⌋ - j))| ≤
      (2 * (windowRadius η h : ℝ) + 1) * (5 * h / η) := by
  obtain ⟨hlo, hhi⟩ := log_floor_exp_bounds hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋ with ht
  set ρ := windowRadius η h with hρ
  set D : ℤ → ℝ := fun j => e (μ / (β * Real.exp ((j : ℝ) * h))) - sampleExp e h (t - j) with hD
  have hsub : ∑ j ∈ Finset.Ico j₁ j₂, D j =
      ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact sample_error_eq_zero_outside_window he hη eta_le_one_div_fifty hh hβ hμ hj
  have hmem : μ ∈ Set.Icc (β * Real.exp ((t : ℝ) * h)) (β * Real.exp (((t : ℝ) + 1) * h)) := ⟨hlo, hhi.le⟩
  have hcard : ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card ≤ 2 * ρ + 1 := by
    calc ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card
        ≤ (Finset.Icc (t - ρ) (t + ρ)).card := Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * ρ + 1 := by rw [Int.card_Icc]; omega
  change |∑ j ∈ Finset.Ico j₁ j₂, D j| ≤ _
  rw [hsub]
  calc |∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j|
      ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), |D j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), 5 * h / η :=
        Finset.sum_le_sum fun j _ => mollifier_sample_error_le2 he hη eta_le_one_div_fifty hh hh' hβ hmem
    _ = ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card * (5 * h / η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ : ℝ) + 1) * (5 * h / η) := by
        gcongr
        exact_mod_cast hcard

theorem log_window_weight_error_le {e : ℝ → ℝ} {η h β : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / sampleSum e η h - logWindowWeight e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 : η / (50 * h) ≤ sampleSum e η h := sample_sum_lower_bound he hη eta_le_one_div_fifty hh hh'
  have hScalePos : 0 < sampleSum e η h := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · have hm : logWindowWeight e η h β j₁ j₂ μ = 0 := by simp [logWindowWeight, not_lt.mpr hμ]
    simp only [rescaled_eq_zero_of_nonpos he eta_le_one_div_fifty hβ hμ,         zero_div, Finset.sum_const_zero, hm, sub_zero, abs_zero]
    positivity
  · rw [log_window_weight_eq_sample_sum_div hμ, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hScalePos]
    have key := abs_sum_sample_error_le he hη eta_le_one_div_fifty hh hh' hβ hμ j₁ j₂
    obtain ⟨-, hStepBound⟩ := window_radius_mul_step_bounds hη hh
    have hFifteenHLeEta : h * 15 ≤ η := by nlinarith
    have hnum : 0 ≤ (2 * (windowRadius η h : ℝ) + 1) * (5 * h / η) := by positivity
    calc _ ≤ (2 * (windowRadius η h : ℝ) + 1) * (5 * h / η) / sampleSum e η h := by gcongr
      _ ≤ (2 * (windowRadius η h : ℝ) + 1) * (5 * h / η) / (η / (50 * h)) :=
          div_le_div_of_nonneg_left hnum (by positivity) hS0
      _ ≤ 550 * h / η := by
          rw [div_le_iff₀ (by positivity)]
          have e1 : 550 * h / η * (η / (50 * h)) = 11 := by field_simp; ring
          have e2 : (2 * (windowRadius η h : ℝ) + 1) * (5 * h / η) = 5 * (2 * ((windowRadius η h : ℝ) * h) + h) / η := by
            field_simp
          rw [e1, e2, div_le_iff₀ hη]
          nlinarith

theorem mem_exp_interval_of_window_error {e : ℝ → ℝ} {η h β : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (hNonzero : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / sampleSum e η h ≠ logWindowWeight e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * Real.exp (((j₁ : ℝ) - windowRadius η h) * h)) (β * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exfalso
    apply hNonzero
    have hm : logWindowWeight e η h β j₁ j₂ μ = 0 := by simp [logWindowWeight, not_lt.mpr hμ]
    simp only [rescaled_eq_zero_of_nonpos he eta_le_one_div_fifty hβ hμ, zero_div, Finset.sum_const_zero, hm]
  · obtain ⟨hlo, hhi⟩ := log_floor_exp_bounds hβ hh hμ
    rw [log_window_weight_eq_sample_sum_div hμ, ← Finset.sum_div] at hNonzero
    have hD : ∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - sampleExp e h (⌊Real.log (μ / β) / h⌋ - j)) ≠ 0 := by
      intro h0
      apply hNonzero
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
      rw [h0]
    obtain ⟨j, hj, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    have hJMemWindow : j ∈ Finset.Icc (⌊Real.log (μ / β) / h⌋ - windowRadius η h) (⌊Real.log (μ / β) / h⌋ + windowRadius η h) := by
      by_contra hnot
      exact hSummandNeZero (sample_error_eq_zero_outside_window he hη eta_le_one_div_fifty hh hβ hμ hnot)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at hJMemWindow
    set t := ⌊Real.log (μ / β) / h⌋
    have h1 : (j₁ : ℝ) - windowRadius η h ≤ (t : ℝ) := by
      have h3 : j₁ - (windowRadius η h : ℤ) ≤ t := by omega
      exact_mod_cast h3
    have h2 : (t : ℝ) + 1 ≤ (j₂ : ℝ) + windowRadius η h := by
      have h3 : t + 1 ≤ j₂ + (windowRadius η h : ℤ) := by omega
      exact_mod_cast h3
    constructor
    · calc β * Real.exp (((j₁ : ℝ) - windowRadius η h) * h) ≤ β * Real.exp ((t : ℝ) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hh.le)) hβ.le
        _ ≤ μ := hlo
    · calc μ ≤ β * Real.exp (((t : ℝ) + 1) * h) := hhi.le
        _ ≤ β * Real.exp (((j₂ : ℝ) + windowRadius η h) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hh.le)) hβ.le

end ZeroEstimates.ShavedTentBounds
