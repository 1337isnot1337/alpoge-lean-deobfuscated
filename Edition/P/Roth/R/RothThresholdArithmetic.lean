/- Reading edition
Proves two real-arithmetic threshold inequalities under RothParameterConditions with
lam = 1/(4(d+2)) and s = 1/(K+e), showing both vanishing thresholds are nonnegative and
clear their height-weighted budgets by at least 1/k.
-/

import P.Roth.R.RothParameterStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem rothFirstThreshold_bounds {n d k K h e t₀ : ℕ} {κ logLower ly J lam s : ℝ} (hG : RothParameterConditions n d k K
    h e t₀ κ) (hlH : 0 < logLower)
    (hlyLower : logLower ≤ ly) (hJ : J = 4 * ((d : ℝ) + 2) * logLower) (hlam : lam = logLower / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, hKe, -, -, -, -, -, -, hkappaUpper, hkappaLower⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hKe4 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKe
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hlamEq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJ]; field_simp
  have hlamNonneg : 0 ≤ lam := by rw [hlamEq]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg hlamNonneg (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [hlam]; exact div_le_div_of_nonneg_right hlyLower hJpos.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [hlamEq]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem rothSecondThreshold_bounds {n d k K h e t₀ : ℕ} {κ logLower lx ly J lam s : ℝ} (hG : RothParameterConditions n d k
    K h e t₀ κ) (hlH : 0 < logLower)
    (hlxLower : logLower ≤ lx) (hlyLower : logLower ≤ ly) (hJ : J = 4 * ((d : ℝ) + 2) * logLower) (hlam : lam = logLower / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, hKe, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hKe4 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKe
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hdk4 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hlamEq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJ]; field_simp
  have hlamNonneg : 0 ≤ lam := by rw [hlamEq]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsQuarter : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hKe4
  refine ⟨mul_nonneg hlamNonneg (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hlxLower hJpos.le
  have hy : lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hlyLower hJpos.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have hy3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have hsScaled : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hsQuarter (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hdk4
      _ = 1 * lam := by rw [hlamEq, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hlamNonneg
  push_cast at hx3 hy3 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end ArithBounds.RothTheorem2
