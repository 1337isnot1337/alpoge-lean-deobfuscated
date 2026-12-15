/- Reading edition
Defines the exponential growth factor at a window index and the rescaled version
multiplied by the base parameter, giving the geometric scale attached to each index of a
cone.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def ExtendedGridPoint.levelScale2 (g : ExtendedGridPoint) (L : ℕ) : ℝ := Real.exp (L * g.η)

def ExtendedGridPoint.scaledLevel2 (g : ExtendedGridPoint) (L : ℕ) : ℝ := g.β * g.levelScale2 L

end ZeroEstimates
