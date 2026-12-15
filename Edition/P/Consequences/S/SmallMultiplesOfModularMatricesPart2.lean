/- Reading edition
Derives conditions on bounded positive multiples of a matrix relating two upper half-plane
points and of the traceless part of a stabilizing matrix.
-/

module

public import P.Consequences.S.SmallDeterminantCompatibilityConditionsPart2
public import P.AdditionalResults.W.WitnessMultiplesFromModularConjugacy
public import P.AdditionalResults.T.TracelessTwistWitnesses

@[expose] public section

namespace ArithmeticResults

theorem exists_matrix_with_small_multiples : intertwinerCompatibleMultiples := by
  intro p hp l hLogHeight2 A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ hPsi9
  exact ModularAction.exists_compatible_witness_multiples hp.out hLogHeight2 hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ hPsi9

theorem traceless_part_small_multiples : twistedCommutatorCompatibleMultiples := by
  intro p hp l _ A hA hs τ hτ J c hIndexJ hc hDvd a
  exact ModularAction.traceless_twist_witness hp.out hA hs hτ hIndexJ hc hDvd a

end ArithmeticResults
