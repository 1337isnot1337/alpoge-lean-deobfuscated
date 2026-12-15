/- Reading edition
Proves the logarithmic coefficient bound log(7p¹⁰(14T²)ᵀ) ≤ 19T(1 + log p) and uses it to
verify the height budget inequality for the auxiliary construction.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open Real

namespace LogHeightBudgetInequality

theorem log_height_budget_le (p T : ℕ) (hp : 1 ≤ p) (hT : 1 ≤ T) (hTPow5 : T ≤ p ^ 2) :
    Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * (1 + Real.log p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTBound9 : (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hTPow5
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hBasic2 : Real.log T ≤ 2 * Real.log p := by
    have h2 := Real.log_le_log (by linarith) hTBound9
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have b_le_T : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have hGradingMax : Real.log 14 ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
    linarith
  have hpos : (0 : ℝ) < p := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hL : Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) =
      Real.log 7 + 10 * Real.log p + T * (Real.log 14 + 2 * Real.log T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left hBasic2 hTPos.le, mul_le_mul_of_nonneg_left hGradingMax hTPos.le,
    mul_le_mul_of_nonneg_left hT' lp]

end LogHeightBudgetInequality

theorem log_height_budget_holds : LogHeightBudgetInequality := by
  intro d p T h hp hT hTPow5 hh
  have hL := LogHeightBudgetInequality.log_height_budget_le p T hp hT hTPow5
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : torsionHeightBound d h p = 10 ^ 8 + 10 ^ 4 * d * (h + Real.log p + 1) := rfl
  set S := torsionHeightBound d h p
  set x : ℝ := d * (1 + Real.log p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxS : 10 ^ 4 * x ≤ S := by
    rw [hS, hx]
    nlinarith [mul_nonneg hd hh]
  have hEight : 10 ^ 8 ≤ S := by
    rw [hS]
    have : 0 ≤ (d : ℝ) * (h + Real.log p + 1) := by positivity
    linarith
  have hDegreeBound : (d : ℝ) * Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * x := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have hTMul2 : (T : ℝ) * (10 ^ 4 * x) ≤ T * S := mul_le_mul_of_nonneg_left hxS (by linarith)
  have hST : S * (T + 3) ≤ S * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hLargeMulLe : 10 ^ 8 * (S * T) ≤ S * (S * T) :=
    mul_le_mul_of_nonneg_right hEight (by nlinarith)
  nlinarith

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
