/- Reading edition
Combines reduction to primitive characters with the right-half-plane zero-free hypothesis
and RH to place all critical-strip Dirichlet L-function zeros on the critical line.
-/

module

public import P.ZeroEstimates.P.PrimitiveCharacterCriticalLineZeros
public import P.ZeroEstimates.Z.ZerosTransferToPrimitiveCharacter
public import P.ZeroEstimates.P.PrincipalCharacterZerosFromRH

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem dirichlet_grh_of_zero_free_and_rh (hH : dirichletZeroFreeRightHalfPlane) (hRH : RiemannHypothesis) :
    GeneralizedRiemannHypothesis := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    primitive_lfunction_zero_of_zero χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have hPrimitiveEqOne : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [hPrimitiveEqOne] at hz'
    exact principal_zero_re_eq_half_of_rh hRH χ.conductor h0 h1 hz'
  · exact primitive_zero_re_eq_half_of_zero_free hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end ZeroEstimates.FieldBounds
