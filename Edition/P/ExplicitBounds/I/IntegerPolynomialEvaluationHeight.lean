/- Reading edition
For F in ℤ[ι] with card ι ≤ k, totalDegree F ≤ k, Q > 0, Q * integerLogHeight
(coeff d) ≤ J, and natural x i ≤ B, bounds |F.support| ≤ (k+1)^k and |coeff d| ≤
exp(J/Q) to prove integerLogHeight (eval x F) ≤ J/Q + (k+1) log((B+2)(k+1)).
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

private lemma integerLogHeight_nonneg (c : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight c := Real.log_nonneg (le_max_left _ _)

private lemma abs_le_exp_of_scaled_height_le {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q)
    (h : Q * ArithmeticCore.integerLogHeight c ≤ J) : |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (ArithmeticCore.integerLogHeight c) := (Real.exp_log (lt_max_of_lt_left one_pos)).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 <| (le_div_iff₀ hQ').2 (by linarith)

private lemma support_card_le_of_degree_sum_le {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) :
    F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (hsum d hd)
    _ = (k + 1) ^ Fintype.card ι := by simp
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right k.succ_pos hι

theorem polynomial_evaluation_height_bound : PolynomialEvaluationHeightBound := by
  intro ι _ k Q B J F x hι hQ hx ⟨hDegLe, hc⟩
  have hJNonneg : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) (integerLogHeight_nonneg _)).trans (hc 0)
  have hOneLe : 1 ≤ ((B : ℝ) + 2) * (k + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [B.cast_nonneg (α := ℝ)])
      (by linarith [k.cast_nonneg (α := ℝ)])
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    simpa [Finsupp.sum_fintype] using (le_totalDegree hd).trans hDegLe
  have hmono : ∀ d ∈ F.support, ∏ i, (x i : ℝ) ^ d i ≤ ((B : ℝ) + 1) ^ k := fun d hd =>
    calc ∏ i, (x i : ℝ) ^ d i ≤ ∏ i, ((B : ℝ) + 1) ^ d i := by
          gcongr with i
          exact (Nat.cast_le.2 (hx i)).trans (le_add_of_nonneg_right zero_le_one)
      _ = ((B : ℝ) + 1) ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by simp) (hsum d hd)
  have hAbsEval : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)|
      ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_of_nonneg (a := ∏ i, (x i : ℝ) ^ d i) (by positivity)]
          exact mul_le_mul (abs_le_exp_of_scaled_height_le hQ (hc d)) (hmono d hd) (by positivity)
            (Real.exp_pos _).le
      _ = F.support.card * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (Real.exp _)]
      _ ≤ ((k : ℝ) + 1) ^ k * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          gcongr
          exact_mod_cast support_card_le_of_degree_sum_le F hι hsum
      _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
          rw [← mul_assoc, ← mul_pow, mul_comm ((k : ℝ) + 1)]
          gcongr
          calc (((B : ℝ) + 1) * (k + 1)) ^ k ≤ (((B : ℝ) + 2) * (k + 1)) ^ k := by
                gcongr; linarith
            _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) := pow_le_pow_right₀ hOneLe k.le_succ
  have hM : 1 ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLe) (Real.one_le_exp (by positivity))
  calc ArithmeticCore.integerLogHeight (eval (fun m => (x m : ℤ)) F)
      ≤ Real.log ((((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q)) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hM hAbsEval)
    _ = J / Q + (k + 1) * Real.log ((B + 2) * (k + 1)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
        push_cast
        ring

end ArithBounds.PrimeDefectBounds
