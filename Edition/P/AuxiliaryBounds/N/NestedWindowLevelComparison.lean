/- Reading edition
Proves that nested window intervals yield componentwise comparison of ordered level
functions at every index j.
-/

module
public import P.AuxiliaryBounds.R.RowInterpolationOfLevelFunctions
import P.AuxiliaryBounds.M.MeetOperationOrderMonotonicity
import P.AuxiliaryBounds.L.LevelFunctionOrderLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {η l η' l' : ℝ} [W.IsDense]

theorem orderedLevels_le_of_subset (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l') (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l)
    (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact ProjectiveAction.le_pointInsertion h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
