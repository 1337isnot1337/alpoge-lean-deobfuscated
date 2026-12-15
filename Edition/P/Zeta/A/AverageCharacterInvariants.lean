/- Reading edition
Proves that the group average of a representation character equals the dimension of its
invariant subspace, via the averaging projection.
-/

module

public import P.Zeta.I.InducedCharacterStatements

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem averageCharacter_eq_invariantsDim : characterAverageInvariants := by
  intro G _ _ V _ _ _ ρ
  have hCardNe : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hCardNe
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end ZetaTheory
