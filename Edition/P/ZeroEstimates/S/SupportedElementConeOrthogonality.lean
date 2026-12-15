/- Reading edition
Proves that any element supported on a finite set of pair indices satisfies the
cone-metric orthogonality relation with the restricted partition element and the
corresponding index element.
-/

module
public import P.ZeroEstimates.W.WindowWeightsAndTwoSlotForms
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.O.OppositePairNormExpansions
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]

theorem supportedOn_orthogonal {I : Finset CoordSlot} {u : W.M.F} (h : SupportedOn I u) :
    MetricCone.Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) u :=
  (compatible_iff_params_ok (partition_index_opposite I)).1 h.eval_pairing_cancels

end ZeroEstimates
