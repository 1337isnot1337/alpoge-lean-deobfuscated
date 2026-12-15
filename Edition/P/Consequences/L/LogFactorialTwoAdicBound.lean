/- Reading edition
P.M78044 · Comparing a! with its power of 2

Let v₂(a!) be the exponent of 2 in a!. If b ≥ 2¹¹⁰⁰⁰ and a ≤ b, the theorem gives
  log a! ≤ v₂(a!) (log b − 9/10).

The factor on the right depends only on b, so these inequalities can be added for several
factorials whose arguments are at most b. P.M29662 does this for a whole product.

For a ≥ 1024 the reason is that both sides are close to a log a when b = a. Stirling's formula
gives log a! ≤ a log a − a + (log a)/2 + 1 (source lines 11–34), and P.M30681 gives
v₂(a!) ≥ a − m − 1 with m = ⌊log₂ a⌋. So it is enough that
  a log a − a + (log a)/2 + 1 ≤ (a − m − 1)(log a − 9/10).
Stirling provides a saving of a and the claim needs only 9a/10. The remaining a/10 must cover
terms of size about m log a. Using log a ≤ (7/10)(m + 1), this becomes
7(2m + 3)(m + 1) + 20 ≤ 2a. It follows from 2ᵐ ≤ a and m ≥ 10 (lines 36–42). At m = 10 the
two sides of line 37 are 1791 and 2048. This part (lines 44–85) holds for every b ≥ a.

For a < 1024 the size of b is needed (lines 92–120). If a ≤ 1, both sides are 0. If
2 ≤ a < 1024, then v₂(a!) ≥ 1, so it is enough that log a! ≤ log b − 9/10. This holds by the
same Stirling bound, because a log a ≤ 1024 · 7 = 7168 and log b ≥ 11000 log 2 > 7201.
-/

module
public import P.Consequences.B.BinaryFactorialValuationBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem log_factorial_le_stirling {a : ℕ} (ha : a ≠ 0) :
    Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 := by
  have haPos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h1 : Stirling.stirlingSeq a ≤ Real.exp 1 / √2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    simpa using h
  have hpos : 0 < √(2 * a : ℝ) * (a / Real.exp 1) ^ a := by positivity
  have h2 : (a.factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a) := by
    rw [Stirling.stirlingSeq, div_le_iff₀ hpos] at h1
    exact h1
  have h3 : Real.exp 1 / √2 * (√(2 * a : ℝ) * (a / Real.exp 1) ^ a)
      = Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  calc Real.log (a.factorial : ℝ)
      ≤ Real.log (Real.exp 1 * √(a : ℝ) * (a / Real.exp 1) ^ a) :=
        Real.log_le_log (by positivity) (by rw [← h3]; exact h2)
    _ = 1 + Real.log a / 2 + a * (Real.log a - 1) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt haPos.le,
          Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp]
    _ = _ := by ring

private theorem poly_le_two_pow {m : ℕ} (hm : 10 ≤ m) :
    7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

private theorem log_factorial_le_two_adic_of_large {a b : ℕ} (ha : 1024 ≤ a) (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have ha0 : a ≠ 0 := by omega
  have hm : 10 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hle : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  have hk := le_padic_val_two_factorial_add_log a
  set m := Nat.log 2 a
  set k := padicValNat 2 a.factorial
  have hTwoALe : 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 * a :=
    calc 7 * (2 * m + 3) * (m + 1) + 20 ≤ 2 ^ (m + 1) := poly_le_two_pow hm
      _ = 2 * 2 ^ m := by ring
      _ ≤ 2 * a := by omega
  have hTwoALeReal : (7 * (2 * m + 3) * (m + 1) + 20 : ℝ) ≤ 2 * a := by exact_mod_cast hTwoALe
  have haPos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have haLe10 : (a : ℝ) ≤ k + m + 1 := by exact_mod_cast hk
  have hLogTwoBound3 := Real.log_two_lt_d9
  have hLogTwo7 := Real.log_two_gt_d9
  have hTenLeM : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hLogALt : Real.log a < (m + 1) * Real.log 2 := by
    have h : (a : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hlt
    calc Real.log a < Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_lt_log haPos h
      _ = (m + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hLogALower : (m : ℝ) * Real.log 2 ≤ Real.log a := by
    have h : ((2 : ℝ) ^ m) ≤ a := by exact_mod_cast hle
    calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log a := Real.log_le_log (by positivity) h
  have hLogMul : (10 : ℝ) * Real.log 2 ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_right hTenLeM (by linarith)
  have hℓ : 9 / 10 ≤ Real.log a := by linarith
  have hm1 : (m + 1) * Real.log 2 ≤ (m + 1) * (7 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hLogAUpper : Real.log a ≤ 7 / 10 * (m + 1) := by linarith
  have hLogBound : (m + 3 / 2) * Real.log a ≤ (m + 3 / 2) * (7 / 10 * (m + 1)) :=
    mul_le_mul_of_nonneg_left hLogAUpper (by positivity)
  have hL : Real.log a ≤ Real.log b := Real.log_le_log haPos (by exact_mod_cast hab)
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        log_factorial_le_stirling ha0
    _ ≤ (a - m - 1) * (Real.log a - 9 / 10) := by nlinarith
    _ ≤ k * (Real.log a - 9 / 10) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ k * (Real.log b - 9 / 10) := mul_le_mul_of_nonneg_left (by linarith) hKNonneg


theorem log_factorial_le_two_adic {b : ℕ} (hb : 2 ^ 11000 ≤ b) {a : ℕ} (hab : a ≤ b) :
    Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) := by
  have hLogTwoBound3 := Real.log_two_gt_d9
  have hLogTwo7 := Real.log_two_lt_d9
  have hB : (7201 : ℝ) ≤ Real.log b := by
    have hBLarge : ((2 : ℝ) ^ 11000) ≤ b := by exact_mod_cast hb
    calc (7201 : ℝ) ≤ 11000 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 11000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log b := Real.log_le_log (by positivity) hBLarge
  rcases le_or_gt 1024 a with ha | ha
  · exact log_factorial_le_two_adic_of_large ha hab
  rcases le_or_gt a 1 with hACases | hACases
  · rw [Nat.factorial_eq_one.mpr hACases]
    simp
  have ha0 : a ≠ 0 := by omega
  have hk : 1 ≤ padicValNat 2 a.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero a) (Nat.dvd_factorial (by norm_num) hACases)
  have haLe10 : (1 : ℝ) ≤ padicValNat 2 a.factorial := by exact_mod_cast hk
  have haPos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hALe1024 : (a : ℝ) ≤ 1024 := by exact_mod_cast ha.le
  have hLogNonneg : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast hACases.le)
  have hℓ : Real.log a ≤ 7 := by
    have h : (a : ℝ) < 2 ^ 10 := by norm_num; exact_mod_cast ha
    have h' : Real.log a < 10 * Real.log 2 := by
      calc Real.log a < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log haPos h
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  have hMulLogLe : (a : ℝ) * Real.log a ≤ 1024 * 7 := mul_le_mul hALe1024 hℓ hLogNonneg (by norm_num)
  calc Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + Real.log a / 2 + 1 :=
        log_factorial_le_stirling ha0
    _ ≤ Real.log b - 9 / 10 := by linarith
    _ ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10) :=
        le_mul_of_one_le_left (by linarith) haLe10

end ArithmeticResults
