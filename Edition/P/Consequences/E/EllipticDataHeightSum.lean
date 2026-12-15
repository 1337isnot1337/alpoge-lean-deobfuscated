/- Reading edition
Uses elementary normalized height inequalities to bound the combined heights of two
elliptic data tuples in terms of coefficients, coordinates and an auxiliary parameter.
-/

module
public import P.Consequences.W.WeierstrassAuxiliarySystemBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module StatementData

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem real_finrank_pos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem ht_one2 : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem ht_add_le2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := real_finrank_pos (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem ht_mul_le2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) real_finrank_pos.le

private theorem ht_div_le2 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (ht_mul_le2 x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem ht_nat_cast_le_mul_log_two (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := ht_add_le2 (n : F) 1
    rw [ht_one2] at h
    push_cast
    linarith

private theorem ht_pow_le (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, ht_one2, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := ht_mul_le2 (x ^ n) x
    push_cast
    linarith

end Helpers

theorem elliptic_data_height_sum_le {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (curveParamValues a b c j) + ∑ l, ht (curvePointValues a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, curveParamValues, curvePointValues, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have hHtSixLe : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 4
  have hHtTwentySevenLe : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 2
  have haCube := ht_pow_le a 3
  have hb2 := ht_pow_le b 2
  have hx2 := ht_pow_le x 2
  have e1 := ht_add_le2 (4 * a ^ 3) (27 * b ^ 2)
  have e2 := ht_mul_le2 (4 : F) (a ^ 3)
  have hHtMulTwentySeven := ht_mul_le2 (27 : F) (b ^ 2)
  have f1 := ht_div_le2 (3 * x ^ 2 + a) 2
  have f2 := ht_add_le2 (3 * x ^ 2) a
  have hHtMulThree := ht_mul_le2 (3 : F) (x ^ 2)
  have g1 := ht_add_le2 x 1
  have g2 := ht_add_le2 y 1
  rw [ht_one2] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at haCube hb2 hx2
  linarith

end ArithmeticResults.Integral
