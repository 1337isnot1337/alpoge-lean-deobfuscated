/- Reading edition
Combines surjectivity and modular invariance of j with orbit separation to characterize
equal j-values by the action of SL2(ℤ) on the upper half-plane.
-/

module
public import P.Consequences.K.KleinJSurjectivityPart3
public import P.Consequences.E.EqualModularJValuesDetermineOrbitsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem j_surjective_and_orbits : jSurjectiveOrbits := by
  refine ⟨j_surjective, fun τ₁ τ₂ => ⟨exists_sl2_smul_of_modular_j_eq, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (modular_j_smul_eq g τ₁).symm

end ArithmeticResults
