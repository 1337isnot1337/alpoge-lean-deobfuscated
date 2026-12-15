/- Reading edition
For a signed digit expansion, shows that its top and negative parts form a compatible
filtration pair, and that step cancellation is preserved under the box operation.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem signedDigit_filtration_compatible {K : Type} [Field K] (W : EquivariantModel K) (B : SignedDigitExpansion) : Filtration2.IsOpposite (B.top W) (B.neg2 W) := by
  show B.top W ⊞₂ B.neg2 W = 0
  rw [box_comm]
  exact DigitPartitions.neg_box_top2 B

theorem cancelsOnSteps_box {K : Type} [Field K] (W : EquivariantModel K) (B : SignedDigitExpansion) {y y' : W.M.F}
    (hy : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y) (hy' : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y') :
    Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (y ⊞₂ y') :=
  (signedDigit_filtration_compatible W B).compatible_box hy hy'

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
