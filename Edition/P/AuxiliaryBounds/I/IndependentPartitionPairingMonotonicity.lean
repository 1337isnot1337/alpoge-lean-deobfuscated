/- Reading edition
Uses the adapted path distance identity to show that adding an independent scaled
partition cannot increase the stage pairing for stabilizer-fixed points in the fixed
polar.
-/

module
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

theorem pairing_add_indep_partition_le (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Γ Δ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E)
    {Z : SampleDomain → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : Invariant2 Z q) (hQNonneg2 : InFixedPolar q) (hy : Invariant2 Z y)
    (hy0 : InFixedPolar y) (t : ℝ≥0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2 (q ⊞₂ t • partitionValue h.W E)) ≤ (h.stageFactor p).b y ((h.stageFactor p).nu2 q) := by
  classical
  haveI : h.W.IsDense := Ext.isDense h.toExt
  obtain ⟨B, hBSpec, hPairNondeg⟩ := Uniform2.exists_representative_of_blocks hE hi
  have hFE : partitionValue h.W E = B.top h.W := by
    unfold partitionValue SignedDigitExpansion.top
    rw [hBSpec]
  rw [hFE]
  have hcone := Ext.polar_weighted_box h.toExt
  have hTopFixedPolar : InFixedPolar (B.top h.W) := (B.outputNode (W := h.W)).1
  have hNegFixedPolar : InFixedPolar (B.neg2 h.W) := (B.outputNode (W := h.W)).2
  have hZeroFixedPolar : InFixedPolar (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ hTopFixedPolar
    rwa [MetricCone.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | InFixedPolar x ∧ B.On2 x}
  have hKValid : IsBoxCone 𝒦 := by
    refine ⟨⟨hZeroFixedPolar, (on_closed_subcone (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (on_closed_subcone (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (on_closed_subcone (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have hKPolarOn : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x := fun x hx => hx
  have hTopFirstMomentZero : (B.top h.W).mean2 = 0 := hTopFixedPolar.mean2
  have hNegFirstMomentZero : (B.neg2 h.W).mean2 = 0 := hNegFixedPolar.mean2
  have hSmulTopMem : t • B.top h.W ∈ 𝒦 := hKValid.smul t _ ⟨hTopFixedPolar, (SignedDigitExpansion.on_top (W := h.W) B).1⟩
  have hSmulNegMem : t • B.neg2 h.W ∈ 𝒦 := hKValid.smul t _ ⟨hNegFixedPolar, (SignedDigitExpansion.on_top (W := h.W) B).2⟩
  have hAdaptedQ : B.IsAdapted h.W q := Invariant2.agreeOff hq hPairNondeg
  have hAdaptedZero : B.IsAdapted h.W (0 : h.W.M.F) := Invariant2.agreeOff ((stabilizer_fixed_closed_subcone Z).1.zero) hPairNondeg
  have hAdaptedY : B.IsAdapted h.W y := Invariant2.agreeOff hy hPairNondeg
  have hTopNegProductFormulas := subcone_adapted_product_formulas hKValid hKPolarOn hSmulTopMem hSmulNegMem hAdaptedQ hAdaptedZero
  have hTopTopProductFormulas := subcone_adapted_product_formulas hKValid hKPolarOn hSmulTopMem hSmulTopMem hAdaptedQ hAdaptedZero
  have hnt : B.neg2 h.W ⊞₂ B.top h.W = 0 := DigitPartitions.neg_box_top2 (W := h.W) B
  have hsq : norm2 (B.neg2 h.W) ^ 2 + norm2 (B.top h.W) ^ 2 + 2 * pairing2 (B.neg2 h.W) (B.top h.W) = 0 := by
    rw [← normOf_box_sq, hnt, normOf_zero]; ring
  have hAbsGramNegTopLe : |pairing2 (B.neg2 h.W) (B.top h.W)| ≤ norm2 (B.neg2 h.W) * norm2 (B.top h.W) := abs_inner_le_norm_mul_norm _ _
  have hnn : norm2 (B.neg2 h.W) = norm2 (B.top h.W) := by
    have hGramNegTopLower : -(norm2 (B.neg2 h.W) * norm2 (B.top h.W)) ≤ pairing2 (B.neg2 h.W) (B.top h.W) := by
      linarith [neg_abs_le (pairing2 (B.neg2 h.W) (B.top h.W))]
    have hNormDiffSqEq : (norm2 (B.neg2 h.W) - norm2 (B.top h.W)) ^ 2 =
        norm2 (B.neg2 h.W) ^ 2 + norm2 (B.top h.W) ^ 2 - 2 * (norm2 (B.neg2 h.W) * norm2 (B.top h.W)) := by ring
    have h1 : (norm2 (B.neg2 h.W) - norm2 (B.top h.W)) ^ 2 ≤ 0 := by
      rw [hNormDiffSqEq]; linarith [hsq, hGramNegTopLower]
    have h2 : norm2 (B.neg2 h.W) - norm2 (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have hGramTopNegEqNegNormSq : pairing2 (B.top h.W) (B.neg2 h.W) = -norm2 (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [inner_comm]; linarith
  have hsum : t • B.neg2 h.W ⊞₂ t • B.top h.W = 0 := by rw [← smul_box, hnt, MetricCone.smul_zero2]
  have hx0 : (q ⊞₂ t • B.top h.W).mean2 = 0 := by
    rw [Filtration2.degree_box, hQNonneg2.mean2, Filtration2.degree_smul, hTopFirstMomentZero]; ring
  have hu0 : (t • B.neg2 h.W).mean2 = 0 := by rw [Filtration2.degree_smul, hNegFirstMomentZero, mul_zero]
  have hSmulTopFirstMomentZero : (t • B.top h.W).mean2 = 0 := by rw [Filtration2.degree_smul, hTopFirstMomentZero, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.stageFactor p).nu2 (c • t • B.neg2 h.W)) ((h.stageFactor p).nu2 (c • t • B.top h.W)) =
      c * dist (t • B.neg2 h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.neg2 h.W) (t • B.top h.W) =
        dist ((c * t) • B.neg2 h.W) ((c * t) • B.top h.W) := by
      rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, MetricCone.zero_smul', MetricCone.zero_smul', dist_self, dist_self]
    · have hCTPos : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (PartitionPath.F (Setoid.ker E)).IsAdapted2 := partitionPath_isAdapted hE.1
      have hxn : ((PartitionPath.negStep ⊤ B.I).move B.g.1).IsAdapted2 := (negStep_top_adapted B.I).move B.g.2
      have hTopEqKernelPath : B.top h.W = h.W.F (PartitionPath.F (Setoid.ker E)) := by
        unfold SignedDigitExpansion.top; rw [hBSpec]
      have hNegEqMovedStep : B.neg2 h.W = h.W.F ((PartitionPath.negStep ⊤ B.I).move B.g.1) := by
        unfold SignedDigitExpansion.neg2 indexElement
        rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ (negStep_top_adapted B.I)]
      obtain ⟨negIndex, hIn⟩ := hxn
      obtain ⟨topIndex, hTopIndexSpec⟩ := hxt
      have hpn : (((PartitionPath.negStep ⊤ B.I).move B.g.1).scale_transfer_props ((c * t : ℝ≥0) : ℝ)).IsAdapted2 := ⟨negIndex, hIn.scale_transfer_props hCTPos⟩
      have hScaledTopPathAdapted : ((PartitionPath.F (Setoid.ker E)).scale_transfer_props ((c * t : ℝ≥0) : ℝ)).IsAdapted2 := ⟨topIndex, hTopIndexSpec.scale_transfer_props hCTPos⟩
      have hsn : (c * t) • B.neg2 h.W = h.W.F (((PartitionPath.negStep ⊤ B.I).move B.g.1).scale_transfer_props ((c * t : ℝ≥0) : ℝ)) := by
        rw [hNegEqMovedStep, h.W.scale (c * t) _ ha ⟨negIndex, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((PartitionPath.F (Setoid.ker E)).scale_transfer_props ((c * t : ℝ≥0) : ℝ)) := by
        rw [hTopEqKernelPath, h.W.scale (c * t) _ ha ⟨topIndex, hTopIndexSpec⟩]
      have hm1 : ((c * t) • B.neg2 h.W).mean2 = 0 := by rw [Filtration2.degree_smul, hNegFirstMomentZero, mul_zero]
      have hCTTopFirstMomentZero : ((c * t) • B.top h.W).mean2 = 0 := by rw [Filtration2.degree_smul, hTopFirstMomentZero, mul_zero]
      have key := hI p _ _ hpn hScaledTopPathAdapted
      rw [← hsn, ← hst, centered_of_first_moment_zero hm1, centered_of_first_moment_zero hCTTopFirstMomentZero] at key
      exact key
  have hip : pairing2 (q ⊞₂ t • B.top h.W) (t • B.neg2 h.W) + pairing2 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : pairing2 (q ⊞₂ t • B.top h.W) (t • B.neg2 h.W) = pairing2 (t • B.top h.W) (t • B.neg2 h.W) + pairing2 q 0 := by
      rw [box_comm q, ← hTopNegProductFormulas.2.1, box_zero]
    have e2 : pairing2 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = pairing2 (t • B.top h.W) (t • B.top h.W) + pairing2 q 0 := by
      rw [box_comm q, ← hTopTopProductFormulas.2.1, box_zero]
    have e0 : pairing2 q (0 : h.W.M.F) = 0 := by
      have := inner_smul_smul (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, MetricCone.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, inner_smul_smul, inner_smul_smul, hGramTopNegEqNegNormSq, inner_self]; ring
  have hGramYSmulNegZero : pairing2 y (t • B.neg2 h.W) = 0 := by
    rw [inner_comm]; exact gram_eq_zero_of_on_adapted hSmulNegMem.1 hSmulNegMem.2 hAdaptedY
  have hAddTopNegCancel : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.neg2 h.W = q := by
    have := hTopNegProductFormulas.2.2
    rw [box_zero, box_zero] at this
    rw [box_comm q, this, box_comm (t • B.top h.W), hsum, zero_box]
  have key := busemann_add_gram_le (h.stageFactor p) hx0 hu0 hSmulTopFirstMomentZero hy0.mean2 hsum hiso hip
  rw [hGramYSmulNegZero, add_zero, hAddTopNegCancel] at key
  exact key

end ZeroEstimates.Field.Quantitative2
