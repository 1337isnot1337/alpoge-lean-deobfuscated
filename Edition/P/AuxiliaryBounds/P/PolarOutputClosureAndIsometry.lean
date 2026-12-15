/- Reading edition
Shows outputs of adapted points have zero mean and are polar, are closed under scaling,
and that the stage‑factor map preserves and scales distances between them.
-/

module
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

theorem InAdaptedPathRange.first_moment_eq_zero2 {u : h.W.M.F} (hu : InAdaptedPathRange h u) : u.mean2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.degree_norm_embed hx).1

theorem InAdaptedPathRange.outputNode {u : h.W.M.F} (hu : InAdaptedPathRange h u) : InFixedPolar u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact polar_of_adapted_path hx

theorem InAdaptedPathRange.smul {u : h.W.M.F} (hu : InAdaptedPathRange h u) (t : ℝ≥0) : InAdaptedPathRange h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨PartitionPath.topPath, ⟨∅, PartitionPath.topPath_adapted⟩, ?_⟩
    rw [MetricCone.zero_smul2]
    exact h.W.embed_base_eq_zero
  · refine ⟨x.scale_transfer_props t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, hI2⟩ := hx
    exact ⟨I, hI2.scale_transfer_props (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem partition_element_output {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) : InAdaptedPathRange h (partitionValue h.W Z) := by
  exact ⟨_, partitionPath_isAdapted hDataZ, rfl⟩

theorem block_neg_output (B : SignedDigitExpansion) : InAdaptedPathRange h (B.neg2 h.W) := by
  have hg : IsLocalRenaming B.g.1 := B.g.2
  exact ⟨(PartitionPath.negStep ⊤ B.I).move B.g.1, (negStep_top_adapted B.I).move hg, (h.W.actOn_embed B.g (negStep_top_adapted B.I)).symm⟩

theorem InAdaptedPathRange.first_joint_of_inputs (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {u u' : h.W.M.F} (hu : InAdaptedPathRange h u) (hu' : InAdaptedPathRange h u') :
    dist ((h.stageFactor p).nu2 u) ((h.stageFactor p).nu2 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', centered_of_first_moment_zero (h.W.degree_norm_embed hx).1, centered_of_first_moment_zero (h.W.degree_norm_embed hx').1]

theorem InAdaptedPathRange.dist_nu_smul (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {u u' : h.W.M.F} (hu : InAdaptedPathRange h u)
    (hu' : InAdaptedPathRange h u') (t : ℝ≥0) :
    dist ((h.stageFactor p).nu2 (t • u)) ((h.stageFactor p).nu2 (t • u')) = t * dist u u' := by
  rw [(hu.smul t).first_joint_of_inputs hI p (hu'.smul t), MetricCone.dist_smul_smul]

end ZeroEstimates.Field.Quantitative2
