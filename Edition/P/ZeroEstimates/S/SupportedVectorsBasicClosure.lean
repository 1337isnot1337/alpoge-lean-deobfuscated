/- Reading edition
Shows vectors coming from adapted partition paths have vanishing degree, are closed under
scaling, include local and signed-digit constructions, and have distances preserved by
local projections.
-/

module

public import P.ZeroEstimates.A.AdaptedPathIsometryProperty
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {A : ArithmeticModel}

theorem InAdaptedPathRange.first_moment_eq_zero2 {u : A.M.F} (h : InAdaptedPathRange A u) : u.mean2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toEquivariantModel.degree_norm_embed hx).1

theorem InAdaptedPathRange.smul {u : A.M.F} (h : InAdaptedPathRange A u) (t : ℝ≥0) : InAdaptedPathRange A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨PartitionPath.topPath, ⟨∅, PartitionPath.topPath_adapted⟩, ?_⟩
    rw [MetricCone.zero_smul2]
    exact A.toEquivariantModel.embed_base_eq_zero
  · refine ⟨x.scale_transfer_props t, ?_, A.toEquivariantModel.scale t x ht hx⟩
    obtain ⟨I, hI2⟩ := hx
    exact ⟨I, hI2.scale_transfer_props (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem partition_element_representable_of_loc {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) : InAdaptedPathRange A (partitionValue A.toEquivariantModel Z) := by
  exact ⟨_, partitionPath_isAdapted hDataZ, rfl⟩

theorem signed_digit_neg_representable (B : SignedDigitExpansion) : InAdaptedPathRange A (B.neg2 A.toEquivariantModel) := by
  have hg : IsLocalRenaming B.g.1 := B.g.2
  exact ⟨(PartitionPath.negStep ⊤ B.I).move B.g.1, (negStep_top_adapted B.I).move hg, (A.toEquivariantModel.actOn_embed B.g (negStep_top_adapted B.I)).symm⟩

theorem InAdaptedPathRange.first_joint_of_inputs (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : InAdaptedPathRange A u) (h' : InAdaptedPathRange A u') :
    dist ((A.pl ℓ).nu2 u) ((A.pl ℓ).nu2 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed hx).1, centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed hx').1]

theorem InAdaptedPathRange.dist_nu_smul_eq_mul_dist (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : InAdaptedPathRange A u)
    (h' : InAdaptedPathRange A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).nu2 (t • u)) ((A.pl ℓ).nu2 (t • u')) = t * dist u u' := by
  rw [(h.smul t).first_joint_of_inputs hI ℓ (h'.smul t), MetricCone.dist_smul_smul]

end ZeroEstimates
