/- Reading edition
Shows how reduction acts on partition elements and signed digit filtrations and gives
conditions preserving opposition, cancellation, Gram pairings, and filtration sums.
-/

module
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.O.OppositeReductionCompatibility
public import P.ZeroEstimates.D.DisjointBlockOppositeReduction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L)

theorem reduce_preserves_cancel_gram_box {u u' y : h.W.M.F} (hu : InAdaptedPathRange h u) (hu' : InAdaptedPathRange h u')
    (hTopNegCompatible : Filtration2.IsOpposite u u') (h0 : u ⊞₂ u' = 0) (hk : Filtration2.CancelsOnSteps u u' y)
    (hr : Filtration2.IsOpposite (h.restrictValue p u) (h.restrictValue p u')) :
    Filtration2.CancelsOnSteps (h.restrictValue p u) (h.restrictValue p u') (h.restrictValue p y) ∧ pairing2 (h.restrictValue p y) (h.restrictValue p u) = pairing2 y u ∧
      h.restrictValue p (y ⊞₂ u) = h.restrictValue p y ⊞₂ h.restrictValue p u :=
  PathOps.reduce_preserves_cancel_gram_box h p hu hu' hTopNegCompatible h0 hk hr

theorem is_opposite_reduce_disjoint_box_sums {ι : Type} (s : Finset ι) (g : RenamingGroup) (I : ι → Finset CoordSlot)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    Filtration2.IsOpposite (h.restrictValue p (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).top h.W))
      (h.restrictValue p (coneSum s fun i => c i • (SignedDigitExpansion.mk g (I i)).neg2 h.W)) :=
  PathOps.is_opposite_reduce_disjoint_box_sums h p s g I hI c

theorem reduce_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) : h.restrictValue p (partitionValue h.W Z) = partitionValue (h.A.res p.1.P) Z := by
  unfold partitionValue
  exact LocalExpansionData.reduce_filtration_of_adapted h p _ (partitionPath_isAdapted hDataZ)

theorem reduce_top (B : SignedDigitExpansion) : h.restrictValue p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [SignedDigitExpansion.decomposition_eq (W := h.W), SignedDigitExpansion.decomposition_eq (W := h.A.res p.1.P), EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn,
    LocalExpansionData.reduce_action, reduce_partitionElement h p (Locality.loc_restrict _)]

theorem reduce_neg4 (B : SignedDigitExpansion) : h.restrictValue p (B.neg2 h.W) = B.neg2 (h.A.res p.1.P) := by
  unfold SignedDigitExpansion.neg2 indexElement
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, LocalExpansionData.reduce_action, LocalExpansionData.reduce_filtration_of_adapted h p _ (negStep_top_adapted _)]

theorem reduce_smul_top_neg_opposite (B : SignedDigitExpansion) (c : ℝ≥0) :
    Filtration2.IsOpposite (h.restrictValue p (c • B.top h.W)) (h.restrictValue p (c • B.neg2 h.W)) := by
  rw [LocalExpansionData.restrictValue, LocalExpansionData.restrictValue, ReductionData6.reduce_smul, ReductionData6.reduce_smul, ← LocalExpansionData.restrictValue, ← LocalExpansionData.restrictValue, reduce_top, reduce_neg4]
  exact (SignedDigitExpansion.of_equiv2 (W := h.A.res p.1.P) B).smul c

end ZeroEstimates.Field.Quantitative2.LowerBound
