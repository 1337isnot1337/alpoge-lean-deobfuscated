/- Reading edition
For dense W and WindowParams parameters, proves scaleWindow η' l' ⊆ scaleWindow
η l implies Le (L'.G j) (L.G j) for OrderedLevels L, L' by induction on j.
-/

module
public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import P.CoordinateModels.M.MonotonicityOfProjectedComplements
import P.CoordinateModels.N.NestedWindowLiftComparison

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l η' l' : ℝ} [W.IsDense]

theorem orderedLevels_le_of_subset (h : PrimeCoordinates.WindowParams p η l) (h' : PrimeCoordinates.WindowParams p η' l') (sub :
    scaleWindow η' l' ⊆ scaleWindow η l) (L : OrderedLevels D η l)
    (L' : OrderedLevels D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact LevelFunctionOrder.le_of_liftStep_of_subset h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end AuxiliaryTheory.CoordinateModels
