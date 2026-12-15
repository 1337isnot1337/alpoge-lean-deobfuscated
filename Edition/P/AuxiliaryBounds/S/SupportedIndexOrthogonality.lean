/- Reading edition
Shows that for an element supported on an index set, the restricted partition and the
index element are orthogonal relative to it in the cone metric.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.O.OppositePairNormExpansions
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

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
