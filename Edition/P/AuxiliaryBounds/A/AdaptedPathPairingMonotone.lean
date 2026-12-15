/- Reading edition
Under the adapted path distance identity, adding a nonnegative multiple of an independent
nondegenerate partition element to a centered fixed point never increases its local
pairing with another centered fixed point.
-/

module

public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.C.ConeAdaptedImageIsometry
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {A : ArithmeticModel}

theorem pairing_nu_add_indep_partition_le (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Γ Δ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E)
    {Z : SampleDomain → Δ} (hi : Indep E Z) {q y : A.M.F} (hq : Invariant2 Z q) (hQNonneg2 : q.mean2 = 0) (hy : Invariant2 Z y)
    (hy0 : y.mean2 = 0) (t : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 (q ⊞₂ t • partitionValue A.toEquivariantModel E)) ≤ (A.pl ℓ).b y ((A.pl ℓ).nu2 q) := by
  classical
  obtain ⟨B, hRepresentative, hPairNondeg⟩ := Uniform2.exists_representative_of_blocks hE hi
  have hFE : partitionValue A.toEquivariantModel E = B.top A.toEquivariantModel := by
    unfold partitionValue SignedDigitExpansion.top
    rw [hRepresentative]
  rw [hFE]
  set 𝒦 : Set A.M.F := {x | x.mean2 = 0 ∧ B.On2 x} with hKDef4
  have hKValid : IsBoxCone 𝒦 := by
    refine ⟨⟨Filtration2.first_moment_eq_zero2, (on_closed_subcone (X := A.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨by rw [Filtration2.degree_smul, hx.1, mul_zero], (on_closed_subcone (X := A.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨by rw [Filtration2.degree_box, hx.1, hx'.1, add_zero], (on_closed_subcone (X := A.M.F) B).1.box x hx.2 x' hx'.2⟩
  have hKMemProps : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x := fun x hx => ⟨polar_of_firstMoment_eq_zero hx.1, hx.2⟩
  have hTopMomentZero : (B.top A.toEquivariantModel).mean2 = 0 := (B.outputNode (W := A.toEquivariantModel)).1.mean2
  have hNegMomentZero : (B.neg2 A.toEquivariantModel).mean2 = 0 := (B.outputNode (W := A.toEquivariantModel)).2.mean2
  have hSmulTopMem : t • B.top A.toEquivariantModel ∈ 𝒦 := hKValid.smul t _ ⟨hTopMomentZero, (SignedDigitExpansion.on_top (W := A.toEquivariantModel) B).1⟩
  have hSmulNegMem : t • B.neg2 A.toEquivariantModel ∈ 𝒦 := hKValid.smul t _ ⟨hNegMomentZero, (SignedDigitExpansion.on_top (W := A.toEquivariantModel) B).2⟩
  have hBlockQ : B.IsAdapted A.toEquivariantModel q := Invariant2.agreeOff hq hPairNondeg
  have hBlockY : B.IsAdapted A.toEquivariantModel y := Invariant2.agreeOff hy hPairNondeg
  have hBlockZero : B.IsAdapted A.toEquivariantModel (0 : A.M.F) := Invariant2.agreeOff ((stabilizer_fixed_closed_subcone Z).1.zero) hPairNondeg
  have hTopNegProductFormulas := subcone_adapted_product_formulas hKValid hKMemProps hSmulTopMem hSmulNegMem hBlockQ hBlockZero
  have hTopTopProductFormulas := subcone_adapted_product_formulas hKValid hKMemProps hSmulTopMem hSmulTopMem hBlockQ hBlockZero
  have hnt : B.neg2 A.toEquivariantModel ⊞₂ B.top A.toEquivariantModel = 0 := DigitPartitions.neg_box_top2 (W := A.toEquivariantModel) B
  have hsq : norm2 (B.neg2 A.toEquivariantModel) ^ 2 + norm2 (B.top A.toEquivariantModel) ^ 2 + 2 * pairing2 (B.neg2 A.toEquivariantModel) (B.top A.toEquivariantModel) = 0 := by
    rw [← normOf_box_sq, hnt, normOf_zero]; ring
  have hAbsGramLeNormMul : |pairing2 (B.neg2 A.toEquivariantModel) (B.top A.toEquivariantModel)| ≤ norm2 (B.neg2 A.toEquivariantModel) * norm2 (B.top A.toEquivariantModel) := abs_inner_le_norm_mul_norm _ _
  have hnn : norm2 (B.neg2 A.toEquivariantModel) = norm2 (B.top A.toEquivariantModel) := by
    have hNegNormMulLeGram : -(norm2 (B.neg2 A.toEquivariantModel) * norm2 (B.top A.toEquivariantModel)) ≤
        pairing2 (B.neg2 A.toEquivariantModel) (B.top A.toEquivariantModel) := by
      linarith [neg_abs_le (pairing2 (B.neg2 A.toEquivariantModel) (B.top A.toEquivariantModel))]
    have hNormDiffSqEq : (norm2 (B.neg2 A.toEquivariantModel) - norm2 (B.top A.toEquivariantModel)) ^ 2 =
        norm2 (B.neg2 A.toEquivariantModel) ^ 2 + norm2 (B.top A.toEquivariantModel) ^ 2 -
          2 * (norm2 (B.neg2 A.toEquivariantModel) * norm2 (B.top A.toEquivariantModel)) := by ring
    have h1 : (norm2 (B.neg2 A.toEquivariantModel) - norm2 (B.top A.toEquivariantModel)) ^ 2 ≤ 0 := by
      rw [hNormDiffSqEq]; linarith [hsq, hNegNormMulLeGram]
    have h2 : norm2 (B.neg2 A.toEquivariantModel) - norm2 (B.top A.toEquivariantModel) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have hGramTopNegEq : pairing2 (B.top A.toEquivariantModel) (B.neg2 A.toEquivariantModel) = -norm2 (B.top A.toEquivariantModel) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [inner_comm]; linarith
  have hsum : t • B.neg2 A.toEquivariantModel ⊞₂ t • B.top A.toEquivariantModel = 0 := by rw [← smul_box, hnt, MetricCone.smul_zero2]
  have hx0 : (q ⊞₂ t • B.top A.toEquivariantModel).mean2 = 0 := by rw [Filtration2.degree_box, hQNonneg2, Filtration2.degree_smul, hTopMomentZero]; ring
  have hu0 : (t • B.neg2 A.toEquivariantModel).mean2 = 0 := by rw [Filtration2.degree_smul, hNegMomentZero, mul_zero]
  have hSmulTopMomentZero : (t • B.top A.toEquivariantModel).mean2 = 0 := by rw [Filtration2.degree_smul, hTopMomentZero, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((A.pl ℓ).nu2 (c • t • B.neg2 A.toEquivariantModel)) ((A.pl ℓ).nu2 (c • t • B.top A.toEquivariantModel)) =
      c * dist (t • B.neg2 A.toEquivariantModel) (t • B.top A.toEquivariantModel) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.neg2 A.toEquivariantModel) (t • B.top A.toEquivariantModel) =
        dist ((c * t) • B.neg2 A.toEquivariantModel) ((c * t) • B.top A.toEquivariantModel) := by
      rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, MetricCone.zero_smul', MetricCone.zero_smul', dist_self, dist_self]
    · have hCTPos : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (PartitionPath.F (Setoid.ker E)).IsAdapted2 := partitionPath_isAdapted hE.1
      have hxn : ((PartitionPath.negStep ⊤ B.I).move B.g.1).IsAdapted2 := (negStep_top_adapted B.I).move B.g.2
      have hTopEqKer : B.top A.toEquivariantModel = A.F (PartitionPath.F (Setoid.ker E)) := by
        unfold SignedDigitExpansion.top; rw [hRepresentative]
      have hNegEqMove : B.neg2 A.toEquivariantModel = A.F ((PartitionPath.negStep ⊤ B.I).move B.g.1) := by
        unfold SignedDigitExpansion.neg2 indexElement
        rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ (negStep_top_adapted B.I)]
      obtain ⟨negIndex, hIn⟩ := hxn
      obtain ⟨topIndex, hTopIndexSpec⟩ := hxt
      have hpn : (((PartitionPath.negStep ⊤ B.I).move B.g.1).scale_transfer_props ((c * t : ℝ≥0) : ℝ)).IsAdapted2 := ⟨negIndex, hIn.scale_transfer_props hCTPos⟩
      have hScaledTopPathAdapted : ((PartitionPath.F (Setoid.ker E)).scale_transfer_props ((c * t : ℝ≥0) : ℝ)).IsAdapted2 := ⟨topIndex, hTopIndexSpec.scale_transfer_props hCTPos⟩
      have hsn : (c * t) • B.neg2 A.toEquivariantModel = A.F (((PartitionPath.negStep ⊤ B.I).move B.g.1).scale_transfer_props ((c * t : ℝ≥0) : ℝ)) := by
        rw [hNegEqMove, A.toEquivariantModel.scale (c * t) _ ha ⟨negIndex, hIn⟩]
      have hst : (c * t) • B.top A.toEquivariantModel = A.F ((PartitionPath.F (Setoid.ker E)).scale_transfer_props ((c * t : ℝ≥0) : ℝ)) := by
        rw [hTopEqKer, A.toEquivariantModel.scale (c * t) _ ha ⟨topIndex, hTopIndexSpec⟩]
      have hm1 : ((c * t) • B.neg2 A.toEquivariantModel).mean2 = 0 := by rw [Filtration2.degree_smul, hNegMomentZero, mul_zero]
      have hMulSmulTopMomentZero : ((c * t) • B.top A.toEquivariantModel).mean2 = 0 := by rw [Filtration2.degree_smul, hTopMomentZero, mul_zero]
      have key := hI ℓ _ _ hpn hScaledTopPathAdapted
      rw [← hsn, ← hst, centered_of_first_moment_zero hm1, centered_of_first_moment_zero hMulSmulTopMomentZero] at key
      exact key
  have hip : pairing2 (q ⊞₂ t • B.top A.toEquivariantModel) (t • B.neg2 A.toEquivariantModel) + pairing2 (q ⊞₂ t • B.top A.toEquivariantModel) (t • B.top A.toEquivariantModel) = 0 := by
    have e1 : pairing2 (q ⊞₂ t • B.top A.toEquivariantModel) (t • B.neg2 A.toEquivariantModel) = pairing2 (t • B.top A.toEquivariantModel) (t • B.neg2 A.toEquivariantModel) + pairing2 q 0 := by
      rw [box_comm q, ← hTopNegProductFormulas.2.1, box_zero]
    have e2 : pairing2 (q ⊞₂ t • B.top A.toEquivariantModel) (t • B.top A.toEquivariantModel) = pairing2 (t • B.top A.toEquivariantModel) (t • B.top A.toEquivariantModel) + pairing2 q 0 := by
      rw [box_comm q, ← hTopTopProductFormulas.2.1, box_zero]
    have e0 : pairing2 q (0 : A.M.F) = 0 := by
      have := inner_smul_smul (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, MetricCone.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, inner_smul_smul, inner_smul_smul, hGramTopNegEq, inner_self]; ring
  have hGramYSmulNegZero : pairing2 y (t • B.neg2 A.toEquivariantModel) = 0 := by
    rw [inner_comm]; exact gram_eq_zero_of_on_adapted (polar_of_firstMoment_eq_zero hu0) (hKValid.smul t _ ⟨hNegMomentZero, (SignedDigitExpansion.on_top (W := A.toEquivariantModel) B).2⟩).2 hBlockY
  have hAddTopNegCancel : (q ⊞₂ t • B.top A.toEquivariantModel) ⊞₂ t • B.neg2 A.toEquivariantModel = q := by
    have := hTopNegProductFormulas.2.2
    rw [box_zero, box_zero] at this
    rw [box_comm q, this, box_comm (t • B.top A.toEquivariantModel), hsum, zero_box]
  have key := busemann_add_gram_le (A.pl ℓ) hx0 hu0 hSmulTopMomentZero hy0 hsum hiso hip
  rw [hGramYSmulNegZero, add_zero, hAddTopNegCancel] at key
  exact key

end ZeroEstimates
