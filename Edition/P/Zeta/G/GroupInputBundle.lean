/- Reading edition
Assembles eight previously established inputs into a single bundled hypothesis used by
later conditional arguments about Artin and Dedekind statements.
-/

module

public import P.Zeta.C.CharacterInducedLinearDecomposition
public import P.Zeta.C.CharacterPairingPositivity
public import P.Zeta.F.FiniteAbelianCharacterOrthogonality
public import P.Zeta.I.InducedPowerSumKernel
public import P.Zeta.A.AverageInducedLinearCharacter
public import P.Zeta.A.AverageCharacterInvariants
public import P.Zeta.I.InvolutionCharacterSplitting
public import P.Zeta.I.InducedRepresentationConstruction

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem bundled_inputs_hold : characterTheoryInputs :=
  ⟨character_eq_int_sum_induced, positiveType_character_pairing_nonneg, cyclic_orthogonality_holds, sum_induced_powers_eq_induced_ker, averageInducedCharacter_eq_ite, averageCharacter_eq_invariantsDim, involution_character_decomp, inducedRepresentationExists_holds⟩

end ZetaTheory
