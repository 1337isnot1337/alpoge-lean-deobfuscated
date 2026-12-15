/- Reading edition
Uses the central mollifier sample to bound the normalizing sum below by one eighth and
proves nonnegativity, support and additivity of normalized windows.
-/

module
public import P.ZeroEstimates.L.LogarithmicWindowMollifier

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates
namespace BandIndicatorLemmas

variable {e : ℝ → ℝ} {η h : ℝ}

theorem windowSum_eq_zero_of_far (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (windowRadius η h : ℤ) < |r|) : sampleExp e h r = 0 := by
  by_contra hNonzero
  have hs := he.supp _ hNonzero
  have hρ : η / h ≤ (windowRadius η h : ℝ) := Nat.le_ceil _
  have hr' : (windowRadius η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have hEtaLt : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at hEtaLt
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at hEtaLt
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem one_eighth_le_sample_sum (he : IsLocalizedCutoff η e) (hη : 0 < η) : 1 / 8 ≤ sampleSum e η h := by
  unfold sampleSum
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(windowRadius η h : ℤ)) (windowRadius η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => sampleExp e h r) (fun r _ => he.nonneg _) h0
  have h1 : sampleExp e h 0 = e 1 := by simp [sampleExp]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem sample_sum_pos (he : IsLocalizedCutoff η e) (hη : 0 < η) : 0 < sampleSum e η h := by
  linarith [one_eighth_le_sample_sum (h := h) he hη]

theorem sample_sub_zero_outside_window (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - windowRadius η h) (t + windowRadius η h)) : sampleExp e h (t - j) = 0 := by
  apply windowSum_eq_zero_of_far he hη eta_le_one_div_fifty hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem normalized_window_nonneg (he : IsLocalizedCutoff η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ normalizedWindowSum e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (sample_sum_pos he hη).le

theorem ten_pow_five_le_T2 (he : IsLocalizedCutoff η e) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - windowRadius η h ∨ j₂ + windowRadius η h ≤ t) : normalizedWindowSum e η h j₁ j₂ t = 0 := by
  unfold normalizedWindowSum
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply sample_sub_zero_outside_window he hη eta_le_one_div_fifty hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem mix_rows_add {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    normalizedWindowSum e η h j₁ j₂ t + normalizedWindowSum e η h j₂ j₃ t = normalizedWindowSum e η h j₁ j₃ t := by
  unfold normalizedWindowSum
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end BandIndicatorLemmas
end ZeroEstimates
