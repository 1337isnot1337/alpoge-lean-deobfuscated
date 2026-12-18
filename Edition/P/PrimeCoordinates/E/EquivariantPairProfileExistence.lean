/- Reading edition
Proves Nonempty (ProfileRealization X) for an equivariant filtration pair X on a
unit-mass model M over an algebraically closed characteristic-p field K. Extends an
affine realization to a limit system, transports its profile, and factors back to X.
-/

module

public import P.PrimeCoordinates.S.SaturatedFamiliesAndProfileRealization
public import P.PrimeCoordinates.T.TowerOfExtensionsForProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem nonempty_profile_realization [IsAlgClosed K] (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a) :
    Nonempty (ProfileRealization X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exists_affine_profile_realization ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := AffineWeightedSystem.exists_extension_with_limit ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.nonempty_profileRealization T.src.one
  exact B'.nonempty_of_embedding hM E.i X

end AuxiliaryTheory.PrimeCoordinates
