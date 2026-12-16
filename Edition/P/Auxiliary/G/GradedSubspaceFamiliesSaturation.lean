/- Reading edition
Defines degree-indexed subobject families a e in M.Sub (Fin e), shift stability,
saturation under nonzero linear forms, saturation2 via products of nonzero linear
forms, and pull q via the infimum over r < q of comaps along i = q * j + r.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
public import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev GradedSubspaceFamily (M : FiniteRankModel.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def GradedSubspaceFamily.IsShiftStable (a : GradedSubspaceFamily M) : Prop := ∀ α β e, (a e).map (shiftMatrix α β e) ≤ a (e + 1)
def GradedSubspaceFamily.IsSaturated2 (a : GradedSubspaceFamily M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).comap2 (shiftMatrix α β e) = a e
def GradedSubspaceFamily.saturation2 (a : GradedSubspaceFamily M) : GradedSubspaceFamily M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).comap2 (multMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def residueMatrix (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def GradedSubspaceFamily.pull (q : ℕ) (a : GradedSubspaceFamily M) : GradedSubspaceFamily M := fun e => ⨅ r : Fin q,
    (a _).comap2 (residueMatrix K q r e)
end LocalModels
end AuxiliaryTheory
