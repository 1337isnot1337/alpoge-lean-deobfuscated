/- Reading edition
Shows that the required degree exceeds both r² and κ and is at least the auxiliary weight
bound when d ≥ 1 and r ≥ 2.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart3

namespace ArithmeticCore.A
open ArithmeticCore.HeightElimination

theorem required_degree_bounds : requiredDegreeBounds := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : requiredDegree d r s l m κ = 100 * (Q * X) := by rw [requiredDegree, hX, hQ]; ring
  have hK : auxiliaryWeightBound r s l m = 36 * (r ^ 4 * (baseMultiplicity m * (l + s))) := by rw [auxiliaryWeightBound]; ring
  have hG : κ + 1 ≤ degreeStepFactor d κ (d + 1) := by
    rw [degreeStepFactor]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : degreeStepFactor d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have hOneLeRSq : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hRSqLeRFour : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hRFourLeQ : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have hQLeQX : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have hXLeQX : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : baseMultiplicity m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hProdLe : r ^ 4 * (baseMultiplicity m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ hRFourLeQ)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end ArithmeticCore.A
