/- Reading edition
Verifies admissibility of the chosen certificate parameters for j ≥ 2 using lower bounds
on depth and size and an estimate for the depth exponent.
-/

import P.Abc.P.ParameterChoiceExports

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore

private lemma depthExponent_lower_bounds (j : ℕ) (hj : 2 ≤ j) : 4 ≤ depthExponent j ∧ 86 * j + 11 ≤ 11 *
    (2 * depthExponent j + 5) := by
  unfold depthExponent
  omega

private lemma sixteen_le_depth (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ depthExponent j := Nat.pow_le_pow_right (by norm_num) (depthExponent_lower_bounds j hj).1

private lemma polynomialPart_le_instanceSize (j : ℕ) : (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) ≤ size j := by
  unfold size minimumSize
  omega

theorem parameters_admissible : AdmissibleParameters := by
  intro j hj
  have hL := (depthExponent_lower_bounds j hj).2
  have hm := sixteen_le_depth j hj
  have hPolynomialPartLeSize := polynomialPart_le_instanceSize j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold DegreeBalance ambientDegree degreeParameter scaleParameter rankParameter
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * depthExponent j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold scaleParameter
    omega
  · have hr : 3 * rankParameter j + 5 ≤ (rankParameter j + 2) ^ 3 := by
      generalize rankParameter j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (rankParameter j + 2) ^ 3 ≤ (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ ambientDegree j + 1 := by
      unfold ambientDegree scaleParameter
      nlinarith
    have : ambientDegree j + 1 ≤ (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end ArithBounds.Abc.TwoStageMethod
