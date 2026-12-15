/- Reading edition
Expands the logarithmic approximation factor in terms of degree and root discriminant and
bounds it by twice the height error.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphDataPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.NumberFields

private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr six_lt_exp_two

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [six_lt_exp_two])

private lemma one_le_finrank (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma logRootDiscriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma log_approximation_factor_eq (F : Type) [Field F] [NumberField F] :
    logApproximationFactor F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [one_le_finrank F]
  unfold logApproximationFactor idealApproximationConstant
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem number_field_constant_bounds : NumberFieldConstantBounds := by
  intro F _ _
  have hd := one_le_finrank F
  have hL := logRootDiscriminant_nonneg F
  have hLogFinrankNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hLogMulNonneg : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg hLogFinrankNonneg hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold idealApproximationConstant
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
    nlinarith
  · rw [log_approximation_factor_eq]
    unfold fieldComplexity
    nlinarith [log_six_lt_two]
  · unfold fieldComplexity
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hQPos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hQPos.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two, mul_nonneg hLogFinrankNonneg hlq]

end ArithmeticCore.NumberFields.CoordDual.Data2
