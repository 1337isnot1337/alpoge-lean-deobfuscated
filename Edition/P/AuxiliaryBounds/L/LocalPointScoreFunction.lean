/- Reading edition
Defines a score on subobjects combining a base score, log‑prime‑weighted local valuations
at supported places, and Gram pairings of reduced centered filtrations against chosen
points.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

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
