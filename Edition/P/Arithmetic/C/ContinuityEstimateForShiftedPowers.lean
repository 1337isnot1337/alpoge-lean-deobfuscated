/- Reading edition
Uses continuity of an expression involving shifted powers to select a sufficiently large
index beyond a prescribed threshold.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas
import P.Arithmetic.F.FactorialDimensionLimit

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem exists_large_index_for_shifted_powers : BinomialGapStep := by
  intro r c α β θ hα hβ h n₀
  obtain ⟨n₁, h1⟩ := Continuous2.eventually_inv_nat_lt (f := fun x => θ * (1 + c * x) ^ (r + 1) +
    (r + 1) * β * ((1 + c * x) * (1 + (c + r) * x) ^ r)) (by fun_prop) (θ := α) (by simp; linarith)
  obtain ⟨n, hn₀, hn₁⟩ : ∃ n, n ≥ n₀ ∧ n ≥ n₁ := ⟨_, le_max_left n₀ n₁, le_max_right _ _⟩
  obtain ⟨h3, h4⟩ := h1 n hn₁
  refine ⟨n, hn₀, ?_⟩
  have h5 : (n : ℝ) ^ (r + 1) ≤ (r + 1).factorial * (n + (r + 1)).choose (r + 1) := by
    have := Nat.pow_sub_le_descFactorial (n + (r + 1)) (r + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans this
  have hFactChoose : (r.factorial * (n + c + r).choose r : ℝ) ≤ (n + c + r) ^ r := by
    have := Nat.descFactorial_le_pow (n + c + r) r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h7 : (1 + c * (n : ℝ)⁻¹) = (n + c) / n := by field_simp
  have hRatioEq : (1 + (c + r) * (n : ℝ)⁻¹) = (n + c + r) / n := by field_simp; ring
  rw [h7, hRatioEq, div_pow, div_pow, div_mul_div_comm, ← pow_succ', ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (pow_pos h3 _)] at h4
  have hMulLe := mul_le_mul_of_nonneg_left h5 hα
  have hArchMul := mul_le_mul_of_nonneg_left hFactChoose (show (0 : ℝ) ≤ (r + 1) * β * (n + c) by positivity)
  rw [Nat.factorial_succ] at hMulLe ⊢
  push_cast at hMulLe ⊢
  linarith

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
