/- Reading edition
Studies weights built from a radial mollifier on logarithmic windows, proving they lie in
the unit interval, describe threshold intervals, vanish outside windows, and complement
adjacent windows.
-/

module
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates
public import P.ZeroEstimates.U.UnimodalLevelsAndLogGridRounding
public import P.AuxiliaryBounds.L.LogGridIndicatorApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates
namespace LogWindowWeights

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem windowRadius_mul_le (hh : 0 < h₀) : (windowRadius (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold windowRadius
  linarith

theorem logWindowWeight_mem_unit (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : logWindowWeight e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold logWindowWeight
  split_ifs
  · exact normalized_window_mem_unit_interval he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem exists_window_threshold_iff (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hGapLt : j₂ + windowRadius (1 / 20) h₀ < j₃ - windowRadius (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - windowRadius (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + windowRadius (1 / 20) h₀ ∧
      j₃ - windowRadius (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + windowRadius (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have hHZeroSmall2 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := unimodal_superlevel_eq_Ico (F := normalizedWindowSum e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - windowRadius (1 / 20) h₀) (b := j₂ + windowRadius (1 / 20) h₀)
    (c := j₃ - windowRadius (1 / 20) h₀) (hi := j₃ + windowRadius (1 / 20) h₀) hGapLt (by omega)
    (fun t ht => normalized_window_zero_outside he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => normalized_window_zero_outside he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t hLowerLeT hTLtUpper => normalized_window_one_inside he (by norm_num) (by norm_num) hh hHZeroSmall2 (Set.mem_Ico.2 ⟨hLowerLeT, hTLtUpper⟩))
    (normalized_window_monotoneOn_left he (by norm_num) (by norm_num) hh j₂ j₃)
    (normalized_window_antitoneOn_right he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [logWindowWeight, if_pos hμ, ← le_floor_log_iff_exp_le hβ' hh hμ p, ← floor_log_lt_iff_lt_exp hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem support_logWindowWeight (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have hHZeroSmall2 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [logWindowWeight, if_pos hμ] at h0 h1
  rw [← le_floor_log_iff_exp_le hβ' hh hμ, ← floor_log_lt_iff_lt_exp hβ' hh hμ, ← le_floor_log_iff_exp_le hβ' hh hμ,
    ← floor_log_lt_iff_lt_exp hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - windowRadius (1 / 20) h₀ ∨ j₃ + windowRadius (1 / 20) h₀ ≤ t
  · exfalso
    have := normalized_window_zero_outside he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + windowRadius (1 / 20) h₀ ≤ t ∧ t < j₃ - windowRadius (1 / 20) h₀
    · exfalso
      have := normalized_window_one_inside he (by norm_num) (by norm_num) hh hHZeroSmall2 (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem lt_of_logWindowWeight_pos (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [logWindowWeight, if_pos hμ] at h0
  rw [← floor_log_lt_iff_lt_exp hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := normalized_window_zero_outside he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem logWindowWeight_complement (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    logWindowWeight e (1 / 20) h₀ β' 0 j₂ μ = 1 - logWindowWeight e (1 / 20) h₀ β' j₂ j₃ μ := by
  have hHZeroSmall2 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← le_floor_log_iff_exp_le hβ' hh hμ] at hlo
  rw [← floor_log_lt_iff_lt_exp hβ' hh hμ] at hhi
  rw [logWindowWeight, logWindowWeight, if_pos hμ, if_pos hμ]
  have hLogFloorEstimate := normalized_window_add_adjacent (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [normalized_window_one_inside he (by norm_num) (by norm_num) hh hHZeroSmall2 (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at hLogFloorEstimate
  linarith

theorem logWindowWeight_eq_zero_above (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + windowRadius (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    logWindowWeight e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← le_floor_log_iff_exp_le hβ' hh hμ] at hhi
  rw [logWindowWeight, if_pos hμ]
  exact normalized_window_zero_outside he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem logWindowWeight_eq_zero_below (he : IsLocalizedCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(windowRadius (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    logWindowWeight e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold logWindowWeight
  split_ifs with hμ
  · rw [← floor_log_lt_iff_lt_exp hβ' hh hμ] at hlo
    exact normalized_window_zero_outside he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end LogWindowWeights
end ZeroEstimates
