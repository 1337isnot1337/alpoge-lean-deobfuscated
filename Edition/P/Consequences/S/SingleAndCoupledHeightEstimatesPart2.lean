/- Reading edition
Combines logarithmic estimates and error bounds to control one height or the sum of two
coupled heights by explicit multiples of (1+c) log p / (1−5κ/6).
-/

module
public import P.Consequences.E.ExplicitLogarithmicAndContractionBoundsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

private theorem single_height_bound_aux {κ c h L A l M : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) (hc : 0 ≤ c)
    (hL : 1 ≤ L) (hM : 0 ≤ M) (hANonneg24 : 0 ≤ A) (hA : A < 8) (hlNonneg3 : 0 ≤ l) (hl : l ≤ A)
    (hm : κ * (5 / 6 + 2 / M + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤ 1 - 3 * (1 - 5 * κ / 6) / 5)
    (hb : h ≤ (κ * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) + c + A) /
      (1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4))) :
    h + 1 ≤ 100 * (1 + c) * L / (1 - 5 * κ / 6) := by
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hKappaNonneg11 : 0 ≤ κ := by linarith
  have ht : 0 ≤ 1 / M := by positivity
  have hε : 0 ≤ (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
  have h2 : (2 : ℝ) / M = 2 * (1 / M) := by ring
  rw [h2] at hm
  have hD : 3 * (1 - 5 * κ / 6) / 5 ≤ 1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4) := by
    nlinarith [mul_nonneg hKappaNonneg11 ht, mul_nonneg hKappaNonneg11 hε]
  have hDenomPos : 0 < 1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4) := by linarith
  have hb' := (le_div_iff₀ hDenomPos).mp hb
  have hX : 0 ≤ l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A := by linarith
  have hN : κ * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) ≤
      6 / 5 * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) :=
    mul_le_mul_of_nonneg_right hκ.le hX
  have hcLeMul2 : c ≤ c * L := by nlinarith
  rw [le_div_iff₀ hη]
  rcases le_or_gt 0 h with hh | hh
  · have hScaledDLe := mul_le_mul_of_nonneg_left hD hh
    nlinarith
  · nlinarith

theorem single_height_log_bound {κ c h : ℝ} {p : ℕ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) (hc : 0 ≤ c)
    (hL : 1 ≤ log p)
    (hb : h ≤ (κ * (log ((6 * p : ℕ) : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * log 1728) + c +
        log 1728) /
      (1 - κ * (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊ + (1 - 5 * κ / 6) / 10 ^ 4))) :
    h + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6) := by
  have hp : (p : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, log_zero] at hL
    norm_num at hL
  have h6 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact log_mul (by norm_num) hp
  rw [h6] at hb
  exact single_height_bound_aux hκ₁ hκ hc hL (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    log_1728_lt_eight2 (log_nonneg (by norm_num)) (log_le_log (by norm_num) (by norm_num))
    (kappa_ceiling_contraction_bound hκ₁ hκ) hb

private theorem coupled_height_bound_aux {κ c h₁ h₂ P Q₁ Q₂ L A l M : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (hc : 0 ≤ c) (hL : 1 ≤ L) (hANonneg24 : 0 ≤ A) (hA : A < 8) (hlNonneg3 : 0 ≤ l) (hl : l ≤ A)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hm : κ * (5 / 6 + 2 / M + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤ 1 - 3 * (1 - 5 * κ / 6) / 5)
    (hP : P ≤ (1 - 5 * κ / 6) / 10 ^ 4 * (h₁ + h₂ + 1))
    (hQ₁ : Q₁ ≤ h₁ / M) (hQ₂ : Q₂ ≤ h₂ / M)
    (hb₁ : h₁ ≤ κ * (l + L + (5 / 6 + 1 / M) * h₁ + P + Q₂ + 2 * A) + c + A)
    (hb₂ : h₂ ≤ κ * (l + L + (5 / 6 + 1 / M) * h₂ + P + Q₁ + 2 * A) + c + A) :
    h₁ + h₂ + 1 ≤ 200 * (1 + c) * L / (1 - 5 * κ / 6) := by
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hKappaNonneg11 : 0 ≤ κ := by linarith
  have hH : 0 ≤ h₁ + h₂ := by linarith
  have e₁ := mul_le_mul_of_nonneg_left hQ₁ hKappaNonneg11
  have e₂ := mul_le_mul_of_nonneg_left hQ₂ hKappaNonneg11
  have e₃ := mul_le_mul_of_nonneg_left hP hKappaNonneg11
  have e₄ := mul_le_mul_of_nonneg_left hm hH
  have hS : (h₁ + h₂) * (3 * (1 - 5 * κ / 6) / 5) ≤
      κ * (2 * l + 2 * L + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) + 4 * A) + 2 * c + 2 * A := by
    have hDivFirst : h₁ / M = h₁ * (1 / M) := by ring
    have hDivSecond : h₂ / M = h₂ * (1 / M) := by ring
    have hDivTwo : (2 : ℝ) / M = 2 * (1 / M) := by ring
    rw [hDivFirst] at e₁
    rw [hDivSecond] at e₂
    rw [hDivTwo] at e₄
    linarith
  have hX : 0 ≤ 2 * l + 2 * L + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) + 4 * A := by
    have : 0 ≤ (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    linarith
  have hN := mul_le_mul_of_nonneg_right hκ.le hX
  have hcLeMul2 : c ≤ c * L := by nlinarith
  rw [le_div_iff₀ hη]
  nlinarith

theorem coupled_height_log_bound {κ c h₁ h₂ P Q₁ Q₂ : ℝ} {p : ℕ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (hc : 0 ≤ c) (hL : 1 ≤ log p) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hP : P ≤ (1 - 5 * κ / 6) / 10 ^ 4 * (h₁ + h₂ + 1))
    (hQ₁ : Q₁ ≤ h₁ / ⌈8 / (1 - 5 * κ / 6)⌉₊) (hQ₂ : Q₂ ≤ h₂ / ⌈8 / (1 - 5 * κ / 6)⌉₊)
    (hb₁ : h₁ ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊) * h₁ + P + Q₂ +
      2 * log 1728) + c + log 1728)
    (hb₂ : h₂ ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊) * h₂ + P + Q₁ +
      2 * log 1728) + c + log 1728) :
    h₁ + h₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) := by
  have hp : (p : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, log_zero] at hL
    norm_num at hL
  have h6 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact log_mul (by norm_num) hp
  rw [h6] at hb₁ hb₂
  exact coupled_height_bound_aux hκ₁ hκ hc hL (log_nonneg (by norm_num))
    log_1728_lt_eight2 (log_nonneg (by norm_num)) (log_le_log (by norm_num) (by norm_num)) hh₁ hh₂
    (kappa_ceiling_contraction_bound hκ₁ hκ) hP hQ₁ hQ₂ hb₁ hb₂

end ArithmeticResults
