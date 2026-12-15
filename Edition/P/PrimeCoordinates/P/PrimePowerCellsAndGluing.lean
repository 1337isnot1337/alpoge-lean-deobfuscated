/- Reading edition
Defines prime power rounded cells via a choice, graded pieces of a cell decomposition as
meets of opposite steps, and predicates for gluing cells along pieces and for compatible
opposite pairs.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.Auxiliary.G.GradedJetMapOnProjectiveFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime]
theorem inv_prime_pow_ne_zero (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]
def primePowerCell {n n' : M.F} (h : Filtration2.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : LocalModels.CellDecomposition M :=
  (exists_cellDecomposition h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose
def gradedPiece (e : LocalModels.CellDecomposition M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure GluedAlongPieces (e c : LocalModels.CellDecomposition M) (cs : ℤ → LocalModels.CellDecomposition M) : Prop where
  eval_pairing_cancels : Filtration2.CancelsOnSteps e.z e.z' c.z ∧ Filtration2.CancelsOnSteps e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ gradedPiece e m = (cs m).z.step t ⊓ gradedPiece e m ∧
    c.z'.step t ⊓ gradedPiece e m = (cs m).z'.step t ⊓ gradedPiece e m
structure CompatibleOppositePairs2 (α α' β β' : M.F) : Prop where
  second_opposite : Filtration2.IsOpposite α α'
  hOpposite7 : Filtration2.IsOpposite β β'
  eval_pairing_cancels : Filtration2.CancelsOnSteps α α' β ∧ Filtration2.CancelsOnSteps α α' β'

end AuxiliaryTheory.PrimeCoordinates
