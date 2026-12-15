/- Reading edition
Bounds the height of a polynomial evaluation by the degree bound times the input height
plus the degree bound increased by one times the enlarged coefficient bound.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial StatementData

private theorem eval_height_le_with_log_two {F : Type} [Field F] [NumberField F] (b : ℝ) (x : F) :
    ∀ (m : ℕ) (P : F[X]), P.natDegree ≤ m → (∀ k, ht (P.coeff k) ≤ b) →
      ht (P.eval x) ≤ m * (ht x + Real.log 2) + (m + 1) * b := by
  intro m
  induction m with
  | zero =>
    intro P hP hb
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    simpa using hb 0
  | succ m ih =>
    intro P hP hb
    have hQ : P.divX.natDegree ≤ m := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have h₁ := ih P.divX hQ fun k => by simpa [coeff_divX] using hb (k + 1)
    have h₂ := ht_add_le (P.divX.eval x * x) (P.coeff 0)
    have h₃ := ht_mul_le (P.divX.eval x) x
    rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linarith [hb 0]

theorem eval_height_le_of_coeff_bound : PolynomialEvaluationHeightBound3 := by
  intro F _ _ P n b x hP hb
  have hx := ht_nonneg x
  have hb₀ : 0 ≤ b := (ht_nonneg _).trans (hb 0)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := eval_height_le_with_log_two b x n P hP hb
  nlinarith

end ArithmeticResults.HomogeneousMap
