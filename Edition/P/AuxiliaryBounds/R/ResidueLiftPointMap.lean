/- Reading edition
Defines the map sending each sample point to the image of its integer lift in the
algebraic closure of the residue field at a given prime pair.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def residueLiftMap (p : Place2 L) {w : Setup2 L} {N : ℕ} (Z : SampleDomain → ResidueVector w.D N) : SampleDomain → algClosureZMod p.1.P :=
  fun o => p.1.ι (w.galoisIntegerLift 1 Z o)

end ZeroEstimates.Field.Quantitative2.LowerBound
