/- Reading edition
Proves that the determinant of a selected coefficient matrix times any degree-D
homogeneous polynomial equals a combination of selected family members with
adjugate-derived coefficients.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open MvPolynomial

namespace AdjugateRepresentation

theorem mem_degree_exponents_of_degree_eq {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ degreeExponents3 q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end AdjugateRepresentation

theorem adjugate_representation_holds : AdjugateRepresentation := by
  intro F _ q D β e selectionMatrix he g hg
  set M : Matrix (degreeExponents3 q D) (degreeExponents3 q D) F := Matrix.of fun μ ν => (e (selectionMatrix μ)).coeff ν with hM
  set r : degreeExponents3 q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, AdjugateRepresentation.mem_degree_exponents_of_degree_eq ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (selectionMatrix μ)).coeff_eq_zero hν, mul_zero]

end ArithmeticCore.WeightedCopyFamily.MapsToProj
