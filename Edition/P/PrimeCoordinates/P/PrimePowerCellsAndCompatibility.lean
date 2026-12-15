/- Reading edition
Defines rounded cells chosen at prime power scales, the graded pieces of a cell, a gluing
predicate requiring agreement with prescribed cells on each graded piece, and compatible
pairs of opposite filtrations.
-/

module

public import P.PrimeCoordinates.E.EquivariantDimensionMapsAndFiltrations
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit
public import P.Auxiliary.P.ProjectiveFiltrationGradedJets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime]
theorem inv_prime_pow_ne_zero (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def primePowerCell {n n' : M.F} (h : Filtration2.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : LocalModels.CellDecomposition M :=
  (exists_cellDecomposition h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose
def gradedPiece (e : LocalModels.CellDecomposition M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure GluedAlongPieces (e c : LocalModels.CellDecomposition M) (cs : ℤ → LocalModels.CellDecomposition M) : Prop where
  eval_pairing_cancels : Filtration2.CancelsOnSteps e.z e.z' c.z ∧ Filtration2.CancelsOnSteps e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ gradedPiece e m = (cs m).z.step t ⊓ gradedPiece e m ∧
    c.z'.step t ⊓ gradedPiece e m = (cs m).z'.step t ⊓ gradedPiece e m
structure CompatibleOppositePairs2 (α α' β β' : M.F) : Prop where
  second_opposite : Filtration2.IsOpposite α α'
  opposite2 : Filtration2.IsOpposite β β'
  eval_pairing_cancels : Filtration2.CancelsOnSteps α α' β ∧ Filtration2.CancelsOnSteps α α' β'

end AuxiliaryTheory.PrimeCoordinates
