/- Reading edition
Proves elementary inequalities for the absolute logarithmic height on number fields, such
as ht(y+1) and ht(2y) bounded by ht(y)+log 2, invariance under inversion and negation, and
doubling under squaring.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductionsPart2

noncomputable section
namespace ArithmeticCore.F
open NumberField Height

theorem hA8 : DegreeEstimates := by
  intro F _ _ y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hTotalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h1 : logHeight₁ (y + 1) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_add_le y (1 : F)
    rw [logHeight₁_one, hTotalWeightEqFinrank] at this
    linarith
  have h2 : logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, hTotalWeightEqFinrank] at this
    rw [e]
    linarith
  have h3 : logHeight₁ (2 * y) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_mul_le (2 : F) y
    linarith
  have key : ∀ a b : ℝ, a ≤ Module.finrank ℚ F * Real.log 2 + b →
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    intro a b hab
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  refine ⟨key _ _ h1, key _ _ h3, ?_, ?_, ?_⟩
  · unfold StatementData.ht
    rw [logHeight₁_inv]
  · unfold StatementData.ht
    rw [logHeight₁_pow]
    push_cast
    ring
  · unfold StatementData.ht
    rw [logHeight₁_neg]

end ArithmeticCore.F
