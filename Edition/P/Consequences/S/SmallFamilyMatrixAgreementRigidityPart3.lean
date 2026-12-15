/- Reading edition
Shows that pointwise agreement with one of at most six matrix multiples forces global
agreement with a single multiple over 𝔽ₚ for p ≥ 7.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.P.PointwiseAgreementMatrixRigidity

@[expose] public section

namespace ArithmeticResults

open Matrix

theorem matrix_agreement_rigidity : matrixAgreementRigidity := by
  intro p _ μ M M' hp hμ h
  exact matrix_eq_unit_mul_of_pointwise μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, hMulVecEq⟩ => ⟨hU, by rw [hMulVecEq, Matrix.mulVec_mulVec]⟩

end ArithmeticResults
