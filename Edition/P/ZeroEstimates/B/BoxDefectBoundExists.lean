/- Reading edition
Shows there is a threshold such that every sufficiently large constant satisfies the box
defect lower bound, obtained from the box estimate for components.
-/

module
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.N.NormalizedDegreeInequalities
public import P.ZeroEstimates.C.CenteredGramScoreIdentities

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
