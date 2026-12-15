/- Reading edition
Defines a weighted sum over the support of the index data, pairing each place weight with
the local bound of that place evaluated at the assigned level.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def weightedSum8 {h : LocalExpansionData L} (ν : h.LocalPointData) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p)

end ZeroEstimates.Field.Quantitative2
