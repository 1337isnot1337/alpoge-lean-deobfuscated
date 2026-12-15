/- Reading edition
Applies the component estimate to obtain a threshold above which every real constant
satisfies the box defect lower bound.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.C.CenteredGramAndScaledSumIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

variable (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F)

theorem box_estimate_of_components : ∃ c : ℝ, ∀ supportedSet ≥ c, h.BoxDefectLowerBound supportedSet := by
  exact HeightScores.box_estimate_of_components h

end LocalExpansionData

end ZeroEstimates.Field
