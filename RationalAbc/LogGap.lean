import Mathlib.Analysis.SpecialFunctions.Log.Base
import RationalAbc.Reduction

/-!
# The triple logarithm bound for the radical

Alpöge–Anonymous–Claude, project 11. The same family of cutoffs used for
rational abc gives a second estimate. Let x be the third iterated base-two
logarithm of c. For x > 78, the gap between log c and log rad(abc) is at
most 12 log c / (x − 78). Here log without a base means the natural logarithm.

In this argument the exponent index j depends on c. For j ≥ 2, choosing j
as large as the cutoff permits gives a gap smaller than (log c) / j.
-/

namespace RationalAbcReading

-- Project 11 · P.M09223 · lines 54–58
def LogGap (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
-- For a cutoff below tower 2 (A*j + C), the final shift is A + C + 1.
def LogGapReduction : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ tower 2 (A * j + C), LogRadicalAbove j B) →
  LogGap A (A + C + 1 : ℕ)

-- Project 11 · P.M77181 · lines 5–79
-- Increasing n by one squares the double exponential. This extra factor
-- absorbs the loss from converting the base-two logarithm to a natural one.
private lemma tower_le_log_of_triple_log (n c : ℕ) (hc : 4 ≤ c)
    (hx : (n : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 c))) :
    (tower 2 n : ℝ) ≤ Real.log c := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hLogTwo : (2 : ℝ) ≤ Real.logb 2 c := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hc0]
    norm_num
    exact_mod_cast hc
  have hDoublePos : 0 < Real.logb 2 (Real.logb 2 c) := Real.logb_pos one_lt_two (by linarith)
  -- Undo the outer two logarithms, using positivity at each step.
  have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (Real.logb 2 c) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two hDoublePos]
    push_cast
    exact hx
  rw [Real.rpow_natCast] at h2
  have h3 : (2 : ℝ) ^ (((2 ^ (n + 1) : ℕ) : ℝ)) ≤ Real.logb 2 c := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    push_cast
    exact h2
  rw [Real.rpow_natCast] at h3
  have hM : tower 2 n = 2 ^ 2 ^ n := by simp [tower]
  have hsq : (2 : ℝ) ^ 2 ^ (n + 1) = ((2 : ℝ) ^ 2 ^ n) ^ 2 := by
    rw [pow_succ, pow_mul]
  have hM2 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  -- The square of a number ≥ 2 times log 2 is at least the number itself.
  have hChangeBase : Real.log c = Real.log 2 * Real.logb 2 c := by
    rw [← Real.log_div_log]
    field_simp
  have hLogHalf : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [hM, hChangeBase]
  push_cast
  rw [hsq] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans (by norm_num) hLogHalf))]

-- Choose the index using the observed value of c.
theorem logGap_of_bounded_cutoffs : LogGapReduction := by
  intro A C hA hCutoffs a b c ha hb hab habc hc hx
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hLogPos : 0 < Real.log c := Real.log_pos hc1
  have hRadNonneg : 0 ≤ Real.log (naturalRadical (a * b * c)) := Real.log_natCast_nonneg _
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  set x := Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) with hxDef
  have hd : 0 < x - ((A + C + 1 : ℕ) : ℝ) := by linarith
  rw [le_div_iff₀ hd]
  -- The floor gives A*j + C + 1 ≤ x. Its rounding loss costs at most A.
  set j := ⌊(x - C - 1) / A⌋₊ with hjDef
  have hDenominator : x - ((A + C + 1 : ℕ) : ℝ) < A * j := by
    have := (div_lt_iff₀ hA').1 (Nat.lt_floor_add_one ((x - C - 1) / A))
    push_cast
    linarith
  rcases lt_or_ge j 2 with hj | hj
  -- If j < 2, the denominator is at most A. The trivial gap bound suffices.
  · have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hxA : x - ((A + C + 1 : ℕ) : ℝ) ≤ A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hLogPos.le,
      mul_le_mul_of_nonneg_right (show Real.log c - Real.log
          (naturalRadical (a * b * c)) ≤ Real.log c by linarith)
        hd.le]
  -- Now j is admissible. The tower estimate puts log c above its cutoff.
  · obtain ⟨B, hB, hR⟩ := hCutoffs j hj
    have hfl : (j : ℝ) ≤ (x - C - 1) / A := Nat.floor_le
        (div_nonneg (by push_cast at hx; linarith) hA'.le)
    have hn : ((A * j + C : ℕ) : ℝ) + 1 ≤ x := by
      have := (le_div_iff₀ hA').1 hfl
      push_cast
      linarith
    have hAbove : (B : ℝ) ≤ Real.log c :=
      le_trans (by exact_mod_cast hB) (tower_le_log_of_triple_log (A * j + C) c hc hn)
    have hR' := hR a b c ha hb hab habc hAbove
    have hjPos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have e : (1 - 1 / (j : ℝ)) * Real.log c * j = Real.log c * j - Real.log c := by
      field_simp
    -- Multiply the logarithmic gap by j before comparing denominators.
    have hGap : (Real.log c - Real.log (naturalRadical (a * b * c))) * j < Real.log c := by
      nlinarith [mul_lt_mul_of_pos_right hR' hjPos]
    rcases le_or_gt (Real.log c - Real.log (naturalRadical (a * b * c))) 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left hDenominator.le hD.le, mul_le_mul_of_nonneg_left hGap.le hA'.le]

/-- With A = 12 and C = 65 the shift is 12 + 65 + 1 = 78.
This specializes P.M12451, lines 37–38, to an explicit family of cutoffs
and gives the bound stated in P.M23522, lines 9–11. -/
theorem logGap_of_threshold_family (cutoff : ℕ → ℕ)
    (hAbove : ∀ j, 2 ≤ j → LogRadicalAbove j (cutoff j))
    (hSize : ∀ j, 2 ≤ j → cutoff j ≤ tower 2 (12 * j + 65)) :
    LogGap 12 78 := by
  have h : LogGap (12 : ℕ) (78 : ℕ) :=
    logGap_of_bounded_cutoffs 12 65 (by norm_num) fun j hj => ⟨_, hSize j hj, hAbove j hj⟩
  simpa using h

end RationalAbcReading
