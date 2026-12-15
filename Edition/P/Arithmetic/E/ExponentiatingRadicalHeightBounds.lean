/- Reading edition
Converts a logarithmic radical estimate above a height threshold into a multiplicative
lower bound valid at every height by introducing an exponential factor.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2

namespace LogToMultiplicativeRadicalBound

theorem one_le_naturalRadical (m : ℕ) : (1 : ℝ) ≤ (StatementData.abcRadical m : ℝ) := by
  have h : 0 < StatementData.abcRadical m := by
    unfold StatementData.abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem exp_neg_mul_rpow_le_of_log_bound {E c H R : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ c) (hH : 0 < H) (hR : 1 ≤ R)
    (hImp5 : c ≤ Real.log H → E * Real.log H ≤ Real.log R) :
    Real.exp (-(E * c)) * H ^ E ≤ R := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  by_cases hcLe10 : c ≤ Real.log H
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp (Real.log R) := by
          apply Real.exp_le_exp.mpr
          have := hImp5 hcLe10
          nlinarith [mul_nonneg hE hc]
      _ = R := Real.exp_log (by linarith)
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hcLe10)) hE]
      _ = 1 := Real.exp_zero
      _ ≤ R := hR

end LogToMultiplicativeRadicalBound

open LogToMultiplicativeRadicalBound in
theorem exp_radical_bound_of_log_bound : LogToMultiplicativeRadicalBound := by
  intro n δ A hn hδ hA hImp5 g hgDeg hsep B hB a b hab hPairNeZero
  have hb : b ≠ 0 := left_ne_zero_of_mul hPairNeZero
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| := lt_of_lt_of_le one_pos (hb1.trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left 1 _)).trans (hB 0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ (n : ℝ) - 1 - δ := by linarith
  have hc : 0 ≤ A * (1 + B) := mul_nonneg hA (by linarith)
  have key := exp_neg_mul_rpow_le_of_log_bound hE hc hH (one_le_naturalRadical _)
    (hImp5 g hgDeg hsep B hB a b hab hPairNeZero)
  simpa only [mul_assoc] using key

end ArithmeticCore.PolynomialValues2
