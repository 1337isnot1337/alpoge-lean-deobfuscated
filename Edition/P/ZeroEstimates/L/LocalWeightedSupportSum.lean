/- Reading edition
Defines the sum of local Busemann values over the support of local point data, weighted by
normalized logarithms of primes.
-/

module
public import P.ZeroEstimates.Q.QuantitativeLimitData
public import P.ZeroEstimates.L.LocalExpansionHeightDefinitions
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def weightedSum7 {h : LocalExpansionData L} (ν : h.LocalPointData) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p)

end ZeroEstimates.Field.Quantitative2
