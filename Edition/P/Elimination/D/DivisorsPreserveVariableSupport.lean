/- Reading edition
Proves that every divisor of a nonzero multivariate polynomial over a field uses only
variables from the original polynomial’s allowed support.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciples

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem divisorPreservesSupport : SupportedDivisor := by
  intro σ K _ S F R hR hRS hExistsG
  obtain ⟨G, rfl⟩ := hExistsG
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end ArithmeticCore.PolynomialElimination
