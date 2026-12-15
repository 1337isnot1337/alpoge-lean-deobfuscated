/- Reading edition
Defines a multiplier from the resultant bound, verifies that it dominates two degree
expressions, and establishes the corresponding integral model reduction.
-/

import P.Arithmetic.E.ExplicitResultantCoefficientBound
import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.C.CommonDenominatorWithHeightBounds
import P.NumberFields.H.HeightBoundsForNaturalTranslations
import P.NumberFields.C.CommonIntegralScalingWithHouseBounds
import P.NumberFields.I.IntegralWeierstrassModelHeightBounds

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination NumberFields
open ArithmeticCore.D.WittFiltrationCriterion ArithmeticCore.D.TranscendenceBasisAlgSize ArithmeticCore.D.ReductionOrSmallHeightStatement

def scaledMonicPolynomial (a N : ℕ) : ℕ := (normCoeffBoundConstant a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem integral_model_multiplier_bounds (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ scaledMonicPolynomial a N ∧
      normCoeffBoundConstant a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ scaledMonicPolynomial a N := by
  set s := a + N + 2 with hs
  have hTwoLeS : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have hEightLe : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left hTwoLeS 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have hPowThreeFive : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowFiveEight : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSLePowFive : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : scaledMonicPolynomial a N = (normCoeffBoundConstant a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc normCoeffBoundConstant a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ normCoeffBoundConstant a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (normCoeffBoundConstant a N 0 + 1) * (64 * s ^ 8) := by ring

theorem integral_model_reduction_holds : integralModelReduction scaledMonicPolynomial := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := inputHeight G α β lam + fieldConstant2 F with hDef8
  set D := N * (a * (N - 1)) with hDDef
  have hOneLeRank : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hParamBound := curve_data_height_nonneg G α β lam
  have hfe := one_add_log_degree_le_field_constant (F := F)
  have hFieldConst := one_le_field_constant2 (F := F)
  have hX1 : 1 ≤ X := by linarith
  have hXNonneg : 0 ≤ X := by linarith
  have hLogRankNonneg : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, hcBound⟩ := integral_model_multiplier_bounds a N
  set cr := normCoeffBoundConstant a N 0 with hUpper2
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with hQDef
  have hQLeMult : (Q : ℝ) ≤ scaledMonicPolynomial a N := by exact_mod_cast hc1
  have hSumLeMult : (cr : ℝ) * Q + (D + 3) ≤ scaledMonicPolynomial a N := by exact_mod_cast hcBound
  have hCrNonneg : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hLambdaNonneg : 0 ≤ Λ := by rw [hΛ]; positivity
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hScalarCondition : t = 0
  · left
    rw [hScalarCondition, ht_zero6]
    exact hLambdaNonneg
  have hForm := WittFiltrationCriterion.resultant_isHomogeneous hD.form
  have hDiscNeZero := resultant_derivative_ne_zero hD
  obtain ⟨j, hJLe, hJZero, hwj⟩ := exists_shift_weighted_dist_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (normInAdjoinRoot G (derivative G))) (dehomogenize_ne_zero2 hForm hDiscNeZero)
  have hJLe2 : j ≤ Module.finrank ℚ F + D := hJLe.trans (Nat.add_le_add_left (natDegree_dehomogenize_le2 hForm) _)
  have hCompanionEvalNeZero : MvPolynomial.eval ![-(j : F), 1] (normInAdjoinRoot G (derivative G)) ≠ 0 := by
    rwa [eval_aeval_dehomogenize] at hJZero
  have hℓ := log_one_add_le_of_le_add hOneLeRank hJLe2
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with hEllDef
  have hEllNonneg : 0 ≤ ℓ := by positivity
  have hEllLe : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwj (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have hDenomNeZero : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ hScalarCondition]; ring
    rw [e]
    exact mul_ne_zero hScalarCondition hu0
  have hDivEqInvShift : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff hScalarCondition, add_mul, inv_mul_cancel₀ hScalarCondition],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := hwj w
    rw [hDivEqInvShift, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have hHtShift : StatementData.ht t ≤ StatementData.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [hDivEqInvShift, (ArithmeticCore.F.hA8 F (t⁻¹ + (j : F))).2.2.1]
    have h := height_sub_nat_cast_le (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (ArithmeticCore.F.hA8 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, hyEq, hExists, hAlphaBound, hBetaY⟩ := exists_bounded_common_multiplier2 exists_bounded_common_denominator5 G α β lam
  have hB0 : 0 ≤ inputHeight G α β lam + 2 * fieldConstant2 F := by linarith
  obtain ⟨paramIndex, α₁, β₁, lamInt, hMapEq, hFBound, hData, hCoeffBound, hDBound, hRootBound, hBetaBound, hLamCoeffAux⟩ :=
    exists_integral_model_of_common_denominator hD hm0 hB0 hEllNonneg hml hyEq hExists hAlphaBound hBetaY j hℓ
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (inputHeight G α β lam + 2 * fieldConstant2 F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← hMDef] at hCoeffBound hDBound hRootBound hBetaBound hLamCoeffAux
  have hMLe : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (inputHeight G α β lam + 2 * fieldConstant2 F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (inputHeight G α β lam + 2 * fieldConstant2 F) + ℓ) := hMDef
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have hMNonneg : 0 ≤ M := by rw [hMDef]; positivity
  have hScaleLeLambda : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hQLeMult) hXNonneg
    rw [hQDef]
    push_cast
    linarith
  have hMLeLambda : M ≤ Λ := hMLe.trans hScaleLeLambda
  have hmNe0 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have hDerivativePairEq : normInAdjoinRoot (chartTransform paramIndex) (derivative (chartTransform paramIndex)) =
      shearScale (m : F) (j : F) (normInAdjoinRoot G (derivative G)) := by
    rw [hMapEq]
    exact resultant_map_linear_subst hD.form.monic _ _
  have hCompanionAtZeroNeZero : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform paramIndex) (derivative (chartTransform paramIndex))) ≠ 0 := by
    rw [hDerivativePairEq, eval_shear, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_smul_of_homogeneous13 hForm]
    exact mul_ne_zero (pow_ne_zero _ hmNe0) hCompanionEvalNeZero
  have hScaledPoint : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hEvalEq : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (normInAdjoinRoot (chartTransform paramIndex) (derivative (chartTransform paramIndex))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) := by
    rw [hDerivativePairEq, eval_shear, hScaledPoint, eval_smul_of_homogeneous13 hForm]
  have hEval2Eq : (chartTransform paramIndex).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hMapEq, linear_subst_eval hD.form (m : F) (j : F) s t hDenomNeZero, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (normInAdjoinRoot (chartTransform paramIndex) (derivative (chartTransform paramIndex))) = 0 := by
      rw [hEvalEq, hz, mul_zero]
    have hApplyBound := height_bound_of_presentation2 norm_coeff_bound rfl hFBound (L := M + N) (by linarith)
      (fun i e => (hCoeffBound i e).trans (by linarith)) hDBound hCompanionAtZeroNeZero hz' hw'
    have hCrEq : (normCoeffBoundConstant a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [hCrEq] at hApplyBound
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [hQDef]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right hNNonneg hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL hCrNonneg
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right hSumLeMult hXNonneg
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨paramIndex, α₁, β₁, lamInt, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := hLambdaNonneg, form := hFBound, size := fun i e => (hCoeffBound i e).trans hMLeLambda, lead := hCompanionAtZeroNeZero, data := hData,
        small := ⟨hRootBound.trans hMLeLambda, hBetaBound.trans hMLeLambda, fun e => (hLamCoeffAux e).trans hMLeLambda⟩ }, ?_, hEval2Eq, ?_, hw'⟩
    · rw [hEvalEq]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hmNe0 hDenomNeZero)) hz
    · have hCrQNonneg : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ scaledMonicPolynomial a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  hXNonneg
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
