/- Reading edition
Proves the existence of an admissible opposite filtration for a scaled partition element
of a nondegenerate pair that cancels on steps against stabilizer-fixed and fixed-polar
filtrations.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.OppositePartitionExistence
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem exists_grading_with_upperTails {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 (pair2 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative2.InAdaptedPathRange h u' ∧ Filtration2.IsOpposite (t • partitionValue h.W Z) u' ∧
      (∀ y : h.W.M.F, Invariant2 Z y → Filtration2.CancelsOnSteps (t • partitionValue h.W Z) u' y) ∧
      ∀ y : h.W.M.F, InFixedPolar y → Invariant2 Z' y → Filtration2.CancelsOnSteps (t • partitionValue h.W Z) u' y := by
  haveI : h.W.IsDense := h.isDense
  obtain ⟨mappedB, hIs, hMappedSpec⟩ := Uniform2.exists_representative_of_blocks hDataZ.toPaired hDataZ.linear_independent_of_cover
  have htop : mappedB.top h.W = partitionValue h.W Z := SignedDigitExpansion.Is.top (W := h.W) hIs
  have hOpposite : Filtration2.IsOpposite (partitionValue h.W Z) (mappedB.neg2 h.W) := by
    rw [← htop]
    exact SignedDigitExpansion.of_equiv2 (W := h.W) mappedB
  refine ⟨t • mappedB.neg2 h.W, (ZeroEstimates.Field.Quantitative2.block_neg_output mappedB).smul t, hOpposite.smul t, ?_, ?_⟩
  · intro y hy
    have hk : Filtration2.CancelsOnSteps (partitionValue h.W Z) (mappedB.neg2 h.W) y := by
      rw [← htop]
      exact SignedDigitExpansion.cancelsOnSteps_of_on (W := h.W) (Invariant2.on hy (le_of_eq hIs.symm))
    exact hOpposite.compatible_smul_pair hk t
  · intro y _ hy
    have hk : Filtration2.CancelsOnSteps (partitionValue h.W Z) (mappedB.neg2 h.W) y := by
      rw [← htop]
      exact SignedDigitExpansion.cancelsOnSteps_of_adapted (W := h.W) (Invariant2.agreeOff (W := h.W) hy hMappedSpec)
    exact hOpposite.compatible_smul_pair hk t

end ZetaTheory.ImportedHeightTransferSite.OppositePartitionExistence
