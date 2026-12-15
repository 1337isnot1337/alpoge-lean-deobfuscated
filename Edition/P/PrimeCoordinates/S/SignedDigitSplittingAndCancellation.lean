/- Reading edition
Establishes opposite and splitting identities for signed digit expansions, proves step
cancellation for adapted and supported filtrations, and derives additivity of Gram
pairings with partition elements.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropy
public import P.PrimeCoordinates.F.FiniteSupportAndDisjointGeneration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

section EncodesPermutation
variable {I J : Finset CoordSlot}
private theorem adapted_agreeOn (I : Finset CoordSlot) : (PartitionPath.F (agreeOn I)).Adapted2 I := PartitionPath.supported_F le_rfl
private theorem adapted_negStep_top (I : Finset CoordSlot) : (PartitionPath.negStep ⊤ I).Adapted2 I := PartitionPath.supported_negative_step le_top

private theorem F_add_weight (I J : Finset CoordSlot) :
    (PartitionPath.F (agreeOn I)).add (PartitionPath.F (agreeOn J)) = PartitionPath.F (agreeOn (I ∪ J)) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.F, agreeOn_union]
  split_ifs <;> simp
private theorem negStep_top_add (I J : Finset CoordSlot) : (PartitionPath.negStep ⊤ I).add (PartitionPath.negStep ⊤ J) = PartitionPath.negStep ⊤ (I ∪ J) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.negStep, agree_off_union, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem partitionElement_disjoint_union (hd : Disjoint I J) : partitionValue W (restrictTo (I ∪ J)) = partitionValue W (restrictTo I) ⊞₂ partitionValue W (restrictTo J) :=
  (congrArg W.F (F_add_weight I J)).symm.trans (W.add I J _ _ (adapted_agreeOn I) (adapted_agreeOn J) hd)
theorem indexElement_disjoint_union (hd : Disjoint I J) : indexElement W (I ∪ J) = indexElement W I ⊞₂ indexElement W J :=
  (congrArg W.F (negStep_top_add I J)).symm.trans (W.add I J _ _ (adapted_negStep_top I) (adapted_negStep_top J) hd)
theorem partition_index_opposite (I : Finset CoordSlot) : Filtration2.IsOpposite (partitionValue W (restrictTo I)) (indexElement W I) := W.embed_negPair I
private theorem orthogonal_of_disjoint_support {x : PartitionPath CoordSlot} (h : x.Adapted2 I) (hd : Disjoint I J) :
    Orthogonal2 (partitionValue W (restrictTo J)) (indexElement W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.inner_embed_of_disjoint h (adapted_agreeOn J) hd) (W.inner_embed_of_disjoint h (adapted_negStep_top J) hd)).trans (add_zero 0)
theorem indexElement_eq_box_union (hd : Disjoint I J) : indexElement W I = partitionValue W (restrictTo J) ⊞₂ indexElement W (I ∪ J) := by
  rw [indexElement_disjoint_union hd, box_comm (partitionValue W (restrictTo J))]
  exact (Orthogonal2.field_point_ext_of_base_change ((box_comm _ _).trans (partition_index_opposite J)) (orthogonal_of_disjoint_support (adapted_negStep_top I) hd).symm).symm
theorem partition_element_eq (hd : Disjoint I J) : partitionValue W (restrictTo I) = partitionValue W (restrictTo (I ∪ J)) ⊞₂ indexElement W J := by
  rw [partitionElement_disjoint_union hd]
  exact (Orthogonal2.field_point_ext_of_base_change (partition_index_opposite J) (orthogonal_of_disjoint_support (adapted_agreeOn I) hd)).symm

private theorem degree_top_eq_zero (I : Finset CoordSlot) : (partitionValue W (restrictTo I)).mean2 = 0 := (W.degree_norm_embed ⟨I, adapted_agreeOn I⟩).1

theorem cellSplit_of_supported_approxClosure {S : W.M.Sub Unit} (h : S ∈ W.M.approxClosure (supportedSteps PartitionPath.IsAdapted2 W.F I) Unit) :
    Filtration2.IsCellSplit (partitionValue W (restrictTo I)) (indexElement W I) S := by
  refine FiniteRankModel.cell_split_of_mem_generated_closure (partition_index_opposite I) (degree_top_eq_zero I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.embed_add_relation on (PartitionPath.supported_zero (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [PartitionPath.add_zero2] at this
theorem cellSplit_of_disjointGenerated {S : W.M.Sub Unit} (h : IsDisjointGenerated W I S) : Filtration2.IsCellSplit (partitionValue W (restrictTo I)) (indexElement W I) S := by
  refine FiniteRankModel.cell_split_of_mem_generated_closure (partition_index_opposite I) (degree_top_eq_zero I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.embed_add_relation PartitionPath.supported_zero on hd a
  rwa [PartitionPath.add_comm', PartitionPath.add_zero2] at this

theorem SupportedOn.eval_pairing_cancels [W.IsDense] {y : W.M.F} (h : SupportedOn I y) : Filtration2.CancelsOnSteps (partitionValue W (restrictTo I)) (indexElement W I) y := by
  obtain ⟨α, h₀, h₁⟩ := EquivariantModel.IsDense.hundred_le_lam (W := W)
  refine ((partition_index_opposite I).compatible_iff_inner_add_eq_zero y).2 ((isClosed_compatible _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, controlled_approx_of_same_point, -, cmFieldPropertiesProof⟩ := exists_finite_generated_step_approx y (half_pos hε)
  obtain ⟨D, hd, hIndexJ⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have of_equiv2 := partition_index_opposite (W := W) (I ∪ D)
  have cc := isClosedCone_compatible of_equiv2
  have hz : Orthogonal2 (partitionValue W (restrictTo (I ∪ D))) (indexElement W (I ∪ D)) z := (of_equiv2.compatible_iff_inner_add_eq_zero z).1 fun t =>
    cellSplit_of_supported_approxClosure (FiniteRankModel.generated_closure_mono (supported_steps_mono hIndexJ) (FiniteRankModel.generated_mem_closure (cmFieldPropertiesProof t)))
  have top : Filtration2.CancelsOnSteps (partitionValue W (restrictTo D)) (indexElement W D) (partitionValue W (restrictTo (I ∪ D))) := by
    have := W.embed_add_relation (adapted_agreeOn D) (adapted_agreeOn I) hd.symm
    rwa [F_add_weight, Finset.union_comm] at this
  have neg : Filtration2.CancelsOnSteps (partitionValue W (restrictTo D)) (indexElement W D) (indexElement W (I ∪ D)) := by
    have := W.embed_add_relation (adapted_negStep_top D) (adapted_negStep_top I) hd.symm
    rwa [negStep_top_add, Finset.union_comm] at this
  have admissibleMultiplicityFamilies := FiniteRankModel.compatible_proj_of_opposite_pairs h₀ h₁ (partition_index_opposite D) (degree_top_eq_zero D) of_equiv2 top neg fun t => cellSplit_of_disjointGenerated (h.agreeOff hd.symm t)
  rw [(partition_index_opposite D).compatible_iff_inner_add_eq_zero] at top neg admissibleMultiplicityFamilies
  refine ⟨proj _ y, ?_, ((dist_proj_le cc y hz).trans controlled_approx_of_same_point).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, partition_element_eq hd, indexElement_eq_box_union hd, box_comm (partitionValue W (restrictTo D))]
  exact (box_opposite_pairs_compatible ((box_comm _ _).trans (partition_index_opposite D)) of_equiv2 (Orthogonal2.symm top) (Orthogonal2.symm neg)).2 _ (Orthogonal2.symm admissibleMultiplicityFamilies)
    (proj_mem cc y)
end EncodesPermutation

namespace SignedDigitExpansion
theorem Is.top {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) : B.top W = partitionValue W Z := by rw [SignedDigitExpansion.top, ← h]; rfl
theorem partition_element_eq (B : SignedDigitExpansion) : B.top W = B.g • partitionValue W (restrictTo B.I) := by
  rw [partitionValue, ker_restrict, smul_F_of_adapted B.g ⟨_, adapted_agreeOn B.I⟩, PartitionPath.move_F]
  rfl
theorem of_equiv2 (B : SignedDigitExpansion) : Filtration2.IsOpposite (B.top W) (B.neg2 W) := by
  rw [partition_element_eq]
  exact isOpposite_smul B.g (partition_index_opposite B.I)
theorem move_top_neg (g : RenamingGroup) (B : SignedDigitExpansion) : (B.move g).top W = g • B.top W ∧ (B.move g).neg2 W = g • B.neg2 W := by
  rw [partition_element_eq, partition_element_eq]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem neg_eq_pred_nsmul (B : SignedDigitExpansion) :
    B.neg2 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.cast_val_of_dvd else ⊤ := by
  rw [SignedDigitExpansion.neg2, indexElement, smul_F_of_adapted B.g ⟨_, adapted_negStep_top B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [PartitionPath.move, PartitionPath.negStep, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem neg_eq_of_agreeOff_eq {B B' : SignedDigitExpansion} (h : B.cast_val_of_dvd = B'.cast_val_of_dvd) : B.neg2 W = B'.neg2 W := by rw [neg_eq_pred_nsmul, neg_eq_pred_nsmul, h]
private theorem IsAdapted.congr {B B' : SignedDigitExpansion} (h : B.coord3 = B'.coord3) (h' : B.cast_val_of_dvd = B'.cast_val_of_dvd) {y : W.M.F} (hy : B.IsAdapted W y) :
    B'.IsAdapted W y := by
  have back : ∀ {Y Y' : CoordIndex CoordSlot}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, CoordIndex.move_mul, e, ← CoordIndex.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := StepsDisjointGenerated.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem isAdapted_iff_of_relations_eq {B B' : SignedDigitExpansion} (h : B.coord3 = B'.coord3) (h' : B.cast_val_of_dvd = B'.cast_val_of_dvd) (y : W.M.F) :
    B.IsAdapted W y ↔ B'.IsAdapted W y := ⟨IsAdapted.congr h h', IsAdapted.congr h.symm h'.symm⟩
theorem on_top (B : SignedDigitExpansion) : B.On2 (B.top W) ∧ B.On2 (B.neg2 W) := by
  rw [SignedDigitExpansion.On2, SignedDigitExpansion.On2, partition_element_eq, SignedDigitExpansion.neg2, inv_smul_smul, inv_smul_smul]
  exact ⟨supported_of_adapted_path (adapted_agreeOn B.I), supported_of_adapted_path (adapted_negStep_top B.I)⟩
private theorem le_ker_inv_of_move_le_ker {g : RenamingGroup} {Y : CoordIndex CoordSlot} {Z : SampleDomain → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (rename2 g⁻¹ Z) := by
  rw [← CoordIndex.move_le_move_iff g.1, ker_rename, ← CoordIndex.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem Split2.symm {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) : B.Split2 B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem Split2.booleanVertices {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.neg2 W = B₁.neg2 W ⊞₂ B₂.neg2 W ∧ B₁.neg2 W = B₂.top W ⊞₂ B.neg2 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : SignedDigitExpansion} {I}, B.coord3 = (SignedDigitExpansion.mk g I).coord3 → B.top W = g • partitionValue W (restrictTo I) := fun {B I} e => by
    rw [← partition_element_eq ⟨g, I⟩, SignedDigitExpansion.top, SignedDigitExpansion.top, e]
  have neg : ∀ {B : SignedDigitExpansion} {I}, B.cast_val_of_dvd = (SignedDigitExpansion.mk g I).cast_val_of_dvd → B.neg2 W = g • indexElement W I := neg_eq_of_agreeOff_eq
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← smul_box2, ← smul_box2, ← smul_box2, ← partitionElement_disjoint_union hd, ← indexElement_eq_box_union hd,
    ← indexElement_disjoint_union hd]
  exact ⟨rfl, rfl, rfl⟩
theorem Split2.on {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B₁.On2 y) : B.On2 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (on_iff_of_relations_eq v c y).2 (SupportedOn.mono ((on_iff_of_relations_eq v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem Split2.agreeOff {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B.IsAdapted W y) : B₁.IsAdapted W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (isAdapted_iff_of_relations_eq v₁ c₁ y).2 (StepsDisjointGenerated.mono ((isAdapted_iff_of_relations_eq v c y).1 hy) Finset.subset_union_left)
theorem isCone_and_isClosed_adapted (B : SignedDigitExpansion) : TangentRealization {y | B.IsAdapted W y} ∧ IsClosed {y | B.IsAdapted W y} := by
  obtain ⟨cone, closed⟩ := steps_disjoint_generated_closed_cone (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, SignedDigitExpansion.IsAdapted, action_zero]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, SignedDigitExpansion.IsAdapted, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, SignedDigitExpansion.IsAdapted, smul_box2]
    exact cone.box _ hx _ hy
private theorem cancelsOnSteps_of_inv_smul {B : SignedDigitExpansion} {y : W.M.F}
    (h : Filtration2.CancelsOnSteps (partitionValue W (restrictTo B.I)) (indexElement W B.I) (B.g⁻¹ • y)) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y := by
  have := cancelsOnSteps_smul B.g h
  rwa [smul_inv_smul, ← partition_element_eq] at this
theorem cancelsOnSteps_of_adapted {B : SignedDigitExpansion} {y : W.M.F} (h : B.IsAdapted W y) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y :=
  cancelsOnSteps_of_inv_smul fun t => cellSplit_of_disjointGenerated (h t)
end SignedDigitExpansion

variable [W.IsDense]
theorem SignedDigitExpansion.Split2.adapted_left_of_on_right {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B₂.On2 y) : B₁.IsAdapted W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (SignedDigitExpansion.isAdapted_iff_of_relations_eq v₁ c₁ y).2 (SupportedOn.agreeOff ((SignedDigitExpansion.on_iff_of_relations_eq v₂ c₂ y).1 hy) hd)
theorem Invariant2.agreeOff {Z : SampleDomain → Γ} {y : W.M.F} (h : Invariant2 Z y) {B : SignedDigitExpansion} (hDataZ : B.isLocalOffBlock Z) : B.IsAdapted W y := by
  obtain ⟨A, hA⟩ := (hDataZ.1.rename2 B.g⁻¹).exists_generating_set
  have on : CoordIndex.On2 (Setoid.ker (rename2 B.g⁻¹ Z)) (A \ B.I) :=
    (agree_on_sdiff A B.I).le.trans (sup_le hA (SignedDigitExpansion.le_ker_inv_of_move_le_ker hDataZ.2))
  exact ((h.smul B.g⁻¹).supported_on_of_depends_on (dependsOn_iff_kerOn.2 on)).agreeOff Finset.disjoint_sdiff
theorem SignedDigitExpansion.cancelsOnSteps_of_on {B : SignedDigitExpansion} {y : W.M.F} (h : B.On2 y) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y :=
  SignedDigitExpansion.cancelsOnSteps_of_inv_smul (SupportedOn.eval_pairing_cancels h)
theorem SignedDigitExpansion.gram_box_add {B : SignedDigitExpansion} {x y : W.M.F} (hx : B.On2 x) (hy : B.On2 y) :
    pairing2 (B.top W) (x ⊞₂ y) = pairing2 (B.top W) x + pairing2 (B.top W) y :=
  Orthogonal2.inner_box_of_compatible B.of_equiv2 ((B.of_equiv2.compatible_iff_inner_add_eq_zero x).1 (SignedDigitExpansion.cancelsOnSteps_of_on hx)) ((B.of_equiv2.compatible_iff_inner_add_eq_zero y).1 (SignedDigitExpansion.cancelsOnSteps_of_on hy))
theorem gram_box_add [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) {x y : W.M.F} (hx : Invariant2 E x) (hy : Invariant2 E y) :
    pairing2 (partitionValue W E) (x ⊞₂ y) = pairing2 (partitionValue W E) x + pairing2 (partitionValue W E) y := by
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  rw [← hB.top]
  exact SignedDigitExpansion.gram_box_add (hx.on hB.ge) (hy.on hB.ge)

end AuxiliaryTheory.PrimeCoordinates
