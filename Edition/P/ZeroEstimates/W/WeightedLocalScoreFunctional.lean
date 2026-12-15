/- Reading edition
Defines a score for a submodule combining its global score, place-weighted local heights
at points of a data supply, and place-weighted Gram pairings of reductions against test
step functions.
-/

module
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.HeightScores
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def ratIndicator (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.normalizedDegreeScore S + ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.logPrimeWeight p * pairing2 (Filtration2.indicator2 ((h.res p).red S)) (u p)

end ZeroEstimates.Field.HeightScores
