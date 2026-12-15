/- Reading edition
Combines the denominator radical bound, tame conductor comparison and joint height
estimate to bound the height of exceptional j-invariants over number fields.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_add_log_abs_discr2 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma log_1728_le_eight2 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem exceptional_j_height_of_joint_estimate : ExceptionalHeightFromJointEstimate := by
  intro hR hT A hA F _ _ W p hΔ hp hComboSwap13 hPowLe
  have hSizeAux5 := hA (finrank ℚ F) F rfl W hΔ
  have hSplitData := hR F W p hΔ hp (by omega) hPowLe
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := one_le_one_add_log_abs_discr2 (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (jInv2 W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hComboSwap13
  have hRatioBound : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hRatioMul3 := mul_le_mul_of_nonneg_right hRatioBound (ht_nonneg (jInv2 W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (logMinDisc2 W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have hlBound : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [baseHeightConstant, exceptionalJHeightConstant, Nat.cast_ofNat] at hSplitData ⊢
  push_cast
  linarith [log_1728_le_eight2]

end ArithmeticResults.EllipticArithmetic
