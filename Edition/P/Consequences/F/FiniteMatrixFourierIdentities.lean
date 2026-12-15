/- Reading edition
Combines Fourier inversion on two-by-two matrices over prime fields with a character sum
identity detecting scalar multiples of a nonzero matrix.
-/

module
public import P.Consequences.M.MatrixFourierInversion
public import P.Consequences.T.TraceAdjugateCharacterSumIdentity

@[expose] public section

namespace ArithmeticResults

theorem matrix_fourier_identities : MatrixFourierIdentities := by
  intro p _
  exact ⟨double_fourier_transform_eq_neg, fun ψ hψ X => sum_addChar_orthogonal_eq_indicator_span hψ X⟩

end ArithmeticResults
