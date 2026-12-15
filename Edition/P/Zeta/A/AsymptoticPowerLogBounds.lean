/- Reading edition
Proves that polynomials in log x are eventually dominated by x^ϑ, converts x^c ≤ T into
power comparisons, and bounds an exponent budget by n·(log x)².
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.AsymptoticBounds

theorem eventually_log_pow_le_self (k : ℕ) (a b : ℝ) : ∃ N : ℝ, ∀ y : ℝ, N ≤ y → a * Real.log y ^ k + b ≤ y := by
  have hc : (0 : ℝ) < 1 / (2 * (|a| + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n := k)).bound hc)
  refine ⟨max N₁ (max (2 * |b|) 0), fun y hy => ?_⟩
  have hy0 : 0 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hb : 2 * |b| ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have h1 := hN₁ y (le_trans (le_max_left _ _) hy)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hy0] at h1
  have h2 : a * Real.log y ^ k ≤ |a| * |Real.log y ^ k| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |a| * |Real.log y ^ k| ≤ |a| * (1 / (2 * (|a| + 1)) * y) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have hac : |a| * (1 / (2 * (|a| + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : |a| * (1 / (2 * (|a| + 1)) * y) ≤ 1 / 2 * y := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hac hy0
  linarith [le_abs_self b]

theorem eventually_log_pow_le_rpow (ϑ : ℝ) (hTheta13 : 0 < ϑ) (k : ℕ) (a b : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → a * Real.log x ^ k + b ≤ x ^ ϑ := by
  obtain ⟨N, hN⟩ := eventually_log_pow_le_self k (a / ϑ ^ k) b
  have hN1 : (0 : ℝ) ≤ max N 1 := le_trans zero_le_one (le_max_right N 1)
  refine ⟨max 1 ((max N 1) ^ ϑ⁻¹), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hy : N ≤ x ^ ϑ := by
    have h1 : (max N 1) ^ ϑ⁻¹ ≤ x := le_trans (le_max_right _ _) hx
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN1 _) h1 hTheta13.le
    rw [Real.rpow_inv_rpow hN1 hTheta13.ne'] at h2
    exact le_trans (le_max_left _ _) h2
  have h := hN _ hy
  rw [Real.log_rpow hx0, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hTheta13.ne')] at h
  exact h

theorem rpow_le_rpow_of_pow_le2 {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : x ^ α ≤ T ^ r :=
  calc x ^ α ≤ x ^ ((c : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le hx hα
    _ = (x ^ c) ^ r := Real.rpow_natCast_mul (by linarith) c r
    _ ≤ T ^ r := Real.rpow_le_rpow (pow_nonneg (by linarith) c) hT hr

theorem pow_le_rpow_of_pow_le {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (hk : (k : ℝ) ≤ c * r) : x ^ k ≤ T ^ r := by
  rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_pow_le2 hx hT hr hk

theorem neg_rpow_le_of_pow_le {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : T ^ (-r) ≤ x ^ (-α) := by
  have hx0 : 0 < x := by linarith
  have hTNonneg : 0 ≤ T := le_trans (pow_nonneg hx0.le c) hT
  rw [Real.rpow_neg hTNonneg, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 α) (rpow_le_rpow_of_pow_le2 hx hT hr hα)

theorem eventually_add_mul_le_mul_log_sq (c₂ CP ϑ : ℝ) (hTheta13 : 0 < ϑ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 := by
  refine ⟨max 1 (Real.exp (max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3)),
    fun x hx n hxn hnx m G e₀ hmn hG he₀ => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hMaxCPNonneg : 0 ≤ max CP 0 := le_max_right _ _
  have hAbsCoeffNonneg : 0 ≤ |2 * (4 * c₂ / Real.log 2)| := abs_nonneg _
  have hL : max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact le_trans (le_max_right _ _) hx
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 hTheta13.le) hxn
  have hNLeX : (n : ℝ) ≤ x := le_trans hnx (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hln : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hNLeX
  have hNCastNonneg : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : (e₀ : ℝ) ≤ max CP 0 * n * Real.log x :=
    calc (e₀ : ℝ) ≤ CP * n * Real.log n := he₀
      _ ≤ max CP 0 * n * Real.log n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNCastNonneg) hLogNNonneg
      _ ≤ max CP 0 * n * Real.log x := mul_le_mul_of_nonneg_left hln (mul_nonneg hMaxCPNonneg hNCastNonneg)
  have hCoeffLogNLe : 2 * (4 * c₂ / Real.log 2) * Real.log n ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLogNNonneg) (mul_le_mul_of_nonneg_left hln hAbsCoeffNonneg)
  have hG' : (G : ℝ) + 1 ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 := by linarith
  have hGMulMLe : ((G : ℝ) + 1) * m ≤ (|2 * (4 * c₂ / Real.log 2)| * Real.log x + 3) * n :=
    mul_le_mul hG' hmn' (Nat.cast_nonneg _) (by nlinarith)
  have hLMulLogX := mul_le_mul_of_nonneg_right hL (show 0 ≤ Real.log x by linarith)
  have hq : max CP 0 * Real.log x + |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 ≤ Real.log x ^ 2 := by
    nlinarith
  have hQScaled := mul_le_mul_of_nonneg_left hq hNCastNonneg
  push_cast
  nlinarith

end ZetaTheory.ProfileFamilyConstruction.AsymptoticBounds
