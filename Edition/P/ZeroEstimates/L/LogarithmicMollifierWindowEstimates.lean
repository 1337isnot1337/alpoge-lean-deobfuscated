/- Reading edition
Establishes support, normalization, additivity and monotonicity of sampled mollifier
windows, then compares logarithmic grid samples with continuous weights and their
integrals.
-/

module
public import P.ZeroEstimates.L.LogarithmicWindowMollifier
public import P.ZeroEstimates.L.LogWindowMollifierSampling

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates

variable {e : ℝ → ℝ} {η h : ℝ}

namespace LogWindowEstimates

theorem exp_neg_lt_one_sub_quarter (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end LogWindowEstimates

open LogWindowEstimates

theorem sample_eq_zero_outside_radius (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (windowRadius η h : ℤ) < |r|) : sampleExp e h r = 0 := by
  by_contra hNonzero
  have hs := he.supp _ hNonzero
  have hρ : η / h ≤ (windowRadius η h : ℝ) := Nat.le_ceil _
  have h1 : ((windowRadius η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (windowRadius η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, exp_neg_lt_one_sub_quarter       hη eta_le_one_div_fifty]

namespace LogWindowEstimates

theorem sum_sample_sub_eq_sum_Ioc (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, sampleExp e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), sampleExp e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem sum_sample_eq_filter_radius (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, sampleExp e h r =
      ∑ r ∈ s.filter (fun r => -(windowRadius η h : ℤ) ≤ r ∧ r ≤ windowRadius η h), sampleExp e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact sample_eq_zero_outside_radius he hη eta_le_one_div_fifty hh (by rw [lt_abs]; omega)

theorem normalized_window_eq_filtered_sum (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    normalizedWindowSum e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(windowRadius η h : ℤ) ≤ r ∧ r ≤ windowRadius η h), sampleExp e h r) / sampleSum e η h := by
  rw [normalizedWindowSum, sum_sample_sub_eq_sum_Ioc, sum_sample_eq_filter_radius he hη eta_le_one_div_fifty hh]

theorem sample_sum_nonneg (he : IsLocalizedCutoff η e) : 0 ≤ sampleSum e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end LogWindowEstimates

theorem sample_sum_lower_bound (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ sampleSum e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have hEtaDivEq : η / (9 * h) = η / h / 9 := by field_simp
  have hMHLeEtaNinth : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have hEtaRatioLtMSucc : η / h / 9 < (M : ℝ) + 1 := by rw [← hEtaDivEq, hM]; exact Nat.lt_floor_add_one _
  have hMLeCeil : M ≤ windowRadius η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(windowRadius η h : ℤ)) (windowRadius η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have hEighthLeWeight : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ sampleExp e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have hAbsRHLeEtaNinth : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans hMHLeEtaNinth
    rw [abs_le] at hAbsRHLeEtaNinth
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr hAbsRHLeEtaNinth.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, sampleExp e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hEighthLeWeight
    _ ≤ sampleSum e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem normalized_window_add_adjacent {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    normalizedWindowSum e η h j₁ j₂ t + normalizedWindowSum e η h j₂ j₃ t = normalizedWindowSum e η h j₁ j₃ t := by
  rw [normalizedWindowSum, normalizedWindowSum, normalizedWindowSum, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem normalized_window_mem_unit_interval (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : normalizedWindowSum e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < sampleSum e η h := lt_of_lt_of_le (by positivity) (sample_sum_lower_bound he hη eta_le_one_div_fifty hh hh')
  rw [normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, sampleSum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem normalized_window_zero_outside (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - windowRadius η h) (j₂ + windowRadius η h)) : normalizedWindowSum e η h j₁ j₂ t = 0 := by
  rw [normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(windowRadius η h : ℤ) ≤ r ∧ r ≤ windowRadius η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem normalized_window_one_inside (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + windowRadius η h) (j₂ - windowRadius η h)) :
    normalizedWindowSum e η h j₁ j₂ t = 1 := by
  have hS : 0 < sampleSum e η h := lt_of_lt_of_le (by positivity) (sample_sum_lower_bound he hη eta_le_one_div_fifty hh hh')
  rw [normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(windowRadius η h : ℤ) ≤ r ∧ r ≤ windowRadius η h) =
      Finset.Icc (-(windowRadius η h : ℤ)) (windowRadius η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem normalized_window_monotoneOn_left (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (normalizedWindowSum e η h j₁ j₂) (Set.Iic (j₂ - windowRadius η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh, normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh]
  apply div_le_div_of_nonneg_right _ (sample_sum_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem normalized_window_antitoneOn_right (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (normalizedWindowSum e η h j₁ j₂) (Set.Ici (j₁ + windowRadius η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh, normalized_window_eq_filtered_sum he hη eta_le_one_div_fifty hh]
  apply div_le_div_of_nonneg_right _ (sample_sum_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem mollifier_sample_error_le2 (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - sampleExp e h (t - j)| ≤ 5 * h / η :=
  LogWindowSampling.mollifier_sample_error_le he hη eta_le_one_div_fifty hh hh' hβ hμ

theorem scaled_integral_sum_le_window_integral (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / sampleSum e η h ≤
      (∫ μ, logWindowWeight e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + windowRadius η h) * h)) * h / η ^ 2 :=
  LogWindowSampling.normalized_integral_sum_le_window he hη eta_le_one_div_fifty hh hh' hβ j₁ j₂

theorem normalized_exp_sum_le (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / sampleSum e η h ≤
      100 * (β * Real.exp ((j₂ + windowRadius η h) * h)) / η :=
  LogWindowSampling.normalized_exp_grid_sum_le he hη eta_le_one_div_fifty hh hh' hβ j₁ j₂

end ZeroEstimates
