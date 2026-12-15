/- Reading edition
Proves invariance of normalized logarithmic height under automorphisms, inversion and
negation, establishes arithmetic inequalities, and relates normalized height to
multiplicative height.
-/

module
public import P.Consequences.R.RationalDistanceStructureReductions
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance

public section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Height Module StatementData

variable {F : Type} [Field F] [NumberField F]


theorem ht_algEquiv (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := height_automorphism_invariant F τ x

theorem finrank_cast_pos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem ht_nonneg (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_cast_pos.le

theorem ht_inv (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem ht_neg (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem ht_one : ht (1 : F) = 0 := by simp [ht]

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_cast_pos.le

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv y]
  exact ht_mul_le x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_cast_pos (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem ht_sub_le4 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← ht_neg y]
  exact ht_add_le x (-y)

theorem mul_height_eq_exp_finrank_mul_ht (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrank_cast_pos.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end ArithmeticResults.HyperellipticHeights
