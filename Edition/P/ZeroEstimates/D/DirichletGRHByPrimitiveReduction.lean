/- Reading edition
Transfer the strip zero to the primitive character before splitting on its
conductor. Conductor one gives the principal character, handled by RH.
For larger conductor, reflection and the assumed zero-free region force
the real part to be 1/2.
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
  · have hPrimitiveIsPrincipal : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [hPrimitiveIsPrincipal] at hz'
    exact principal_zero_re_eq_half_of_rh hRH χ.conductor h0 h1 hz'
  · exact primitive_zero_re_eq_half_of_zero_free hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end ZeroEstimates.FieldBounds
