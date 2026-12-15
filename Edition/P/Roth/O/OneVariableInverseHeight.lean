/- Reading edition
Proves that for a single coordinate with a·x = 1 the form height of x is bounded by the
form height of a, using that x is the inverse of a.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.S.ScalarHeightsAndFinitePlaceSupport

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem form_height_le_of_mul_eq_one : SingleTermUnitEquationHeightBound := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have hFactorEq2 : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (scalar_height_and_support_bounds K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, hFactorEq2, h2]
  simp

end ArithmeticCore.Roth2.Subspace2
