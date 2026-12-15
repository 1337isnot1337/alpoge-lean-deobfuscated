/- Reading edition
Defines the exponential scale of a grid level as exp(Lη) and its rescaling by the grid
parameter β.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def ExtendedGridPoint.levelScale2 (g : ExtendedGridPoint) (L : ℕ) : ℝ := Real.exp (L * g.η)

def ExtendedGridPoint.scaledLevel2 (g : ExtendedGridPoint) (L : ℕ) : ℝ := g.β * g.levelScale2 L

end ZeroEstimates
