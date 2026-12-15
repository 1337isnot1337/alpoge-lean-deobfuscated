/- Reading edition
Uses an affine profile realization to establish existence of a profile realization for
every equivariant filtration pair over an algebraically closed field of mass-one dimension
theory.
-/

module

public import P.PrimeCoordinates.C.CompatibleFamiliesAndAffineRealization
public import P.PrimeCoordinates.D.DominatedFiltrationPairsExtensions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem exists_realization3 [IsAlgClosed K] (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a) :
    Nonempty (ProfileRealization X) := by
  obtain ⟨O', d, X', hXAux, ⟨B⟩⟩ := exists_affine_profile_realization ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := AffineWeightedSystem.exists_extension_with_limit ⟨⟨_, O', d⟩, X, X', hXAux, B⟩
  exact (P.coordinateTransport T.src.one).elim (ProfileRealization.extension_of_compatible_data hM E.i X)
end AuxiliaryTheory.PrimeCoordinates
