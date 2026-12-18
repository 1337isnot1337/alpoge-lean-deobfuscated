/- Reading edition
Shows that when one window interval is contained in another, the corresponding level
filtrations are pointwise ordered at every level.
-/

module
public import P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2
import P.CoordinateModels.M.MeetOperatorMonotonicityPart2
import P.CoordinateModels.L.LiftStepComparisonZilberPink

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l η' l' : ℝ} [W.IsDense]

theorem level_le_of_window_subset (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l)
    (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact LevelFunctionOrder.le_pointInsertion h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end AuxiliaryTheory.CoordinateModels
