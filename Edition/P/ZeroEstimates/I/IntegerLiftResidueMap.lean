/- Reading edition
Defines the residue map obtained by taking the integer lift associated with the identity
automorphism and applying the chosen residue embedding.
-/

module
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility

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
