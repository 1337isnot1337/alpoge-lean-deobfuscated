/- Reading edition
Bounds a product plus a linear correction by half an eighth power and applies this
estimate to the auxiliary polynomial parameters.
-/

import P.ExplicitBounds.W.WittAuxiliaryReductionStatements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2

theorem auxiliary_sum_le_half_eighth_power (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (hSumLe19 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have hFourLeSPowSix : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have hSqMulFourLeSPowEight : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ hFourLeSPowSix
      _ = S ^ 8 := by ring
  omega

theorem recursive_parameter_half_kappa22_bounds : HalfWeightBudgetBounds := by
  intro N q d t u _ _
  simp only [halfWeightBudget, complexityBound]
  refine auxiliary_sum_le_half_eighth_power _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
