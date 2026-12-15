/- Reading edition
Derives a lifted constraint conclusion under auxiliary growth conditions and replaces
those conditions with an explicit lower threshold for J depending on n and m.
-/

import P.Arithmetic.L.LiftedConstraintsFromScalingModel
import P.Arithmetic.S.ScaleHypothesisParameterChoice

noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory

theorem lifted_constraints_of_aux_bounds (model : HasGaussianFiltrationModel) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m Q' : ℕ}
    {J t : ℝ} (hyp : LiftedConstraints.satisfiesStageHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hQLe2 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((hWMeasurable 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ combinedParameterBound 2000 T.n ≤ J) (hLogBound28 : Real.log J ≤ t) :
    LiftedConstraints.liftedModelPrimeRealization T s m Q' J := by
  obtain ⟨modelData⟩ := model
  obtain ⟨A⟩ := cone_input_of_imported_model modelData
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨-, n0, hQ, hNormEq2⟩ := stageHypotheses_bounds hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.hStageData infinite_depth_scaling_laws T.n _ _ _ _ J t (ScaleApproximation.scale_hypotheses_of_bounds c hT hK hLogBound28).1 hQ hNormEq2 hQLe2
  obtain ⟨S, num, hundred_le_lam, sizes, -⟩ := ScaleApproximation.exists_frobenius_data_with_prescribed_sizes d (DegreeConstants.degree_estimates_two_thousand d) c hT hK hLogBound28 _ s₁ s₂
  exact stage_constraints_of_preliminaries infinite_depth_scaling_laws st ⟨num, hundred_le_lam, hQ, n0, hNormEq2, hQLe2, sizes⟩ hyp tol

def liftedConstraintThreshold (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * combinedParameterBound 2000 n ^ 2)

theorem pow_le_exp {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have hrZeroCond : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos hrZeroCond).trans (by linarith)
  have routing_lower_bound : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have hK6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, routing_lower_bound]
  nlinarith [mul_le_mul_of_nonneg_left l1 hK6, mul_le_mul_of_nonneg_right r1 hrZeroCond.le]

theorem lifted_constraints_of_threshold (model : HasGaussianFiltrationModel) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling}
    {m Q' : ℕ} {J : ℝ} (hyp : LiftedConstraints.satisfiesStageHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hIndexJ : (liftedConstraintThreshold T.n m : ℝ) ≤ J) :
    LiftedConstraints.liftedModelPrimeRealization T s m Q' J := by
  obtain ⟨-, -, hQ, hNormEq2⟩ := stageHypotheses_bounds hyp
  have k1_2 : 1 ≤ combinedParameterBound 2000 T.n := by unfold combinedParameterBound; omega
  have mQ : hWMeasurable 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold hWMeasurable; omega
  unfold liftedConstraintThreshold at hIndexJ
  rw [Nat.cast_pow] at hIndexJ
  have hHundredLeQ2 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have hTwentyOneQBound : (hWMeasurable 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have hPowLe14 : (1 : ℝ) ≤ Q := by linarith
  have hJ8 : 0 < J := (pow_pos (by linarith) _).trans_le hIndexJ
  have hOneLeLogQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (combinedParameterBound 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast k1_2)
  have hLogJ : 200 * (combinedParameterBound 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) hIndexJ
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine lifted_constraints_of_aux_bounds model infinite_depth_scaling_laws st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((hWMeasurable 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeQ2 3)
          have h₂ : (hWMeasurable 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ hPowLe14 (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ hPowLe14 (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans hIndexJ
    · rw [max_eq_right h]
      exact (pow_le_exp (by linarith) (by linarith)).trans_eq (Real.exp_log hJ8)

end ArithmeticCore.E.InfiniteDepthScaling
