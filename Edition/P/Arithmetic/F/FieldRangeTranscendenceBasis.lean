/- Reading edition
Proves that the image of a rational transcendence basis under a ring homomorphism between
characteristic-zero fields forms a rational transcendence basis of the field range of the
homomorphism.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality

theorem is_trans_basis_field_range {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality
