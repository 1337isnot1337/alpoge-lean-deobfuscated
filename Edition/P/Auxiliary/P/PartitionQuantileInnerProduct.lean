/- Reading edition
Defines weights and quantile inner products for partition paths, proving profile
properties, behaviour under scaling, lifting, renaming and disjoint additivity, and that
zero self inner product forces the top path.
-/

module
public import P.Auxiliary.T.TailProfileQuantileMeasures
public import P.Auxiliary.P.PartitionJoinAtAgreement

@[expose] public section

open Set
noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles
open PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : PartitionPath N} {Y Y' : CoordIndex N}

def weight3 (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.joinAt I t)

theorem quantile_eq_weight_quantile (x : PartitionPath N) (I : Finset N) : x.importedProjectiveLevelBound I = quantile (weight3 I x) := rfl

theorem is_tail_profile_of_adapted (h : x.Adapted2 I) : IsTailProfile (partitionEntropy I (agreeOn I)) (weight3 I x) where
  anti _ _ hst := entropy_antitone I (monotone5 h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [weight3, PartitionPath.joinAt, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [weight3, PartitionPath.joinAt, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [weight3, PartitionPath.joinAt, top_le_iff.1 (hb.ge.trans (h.mono ht)), entropy_top]⟩

theorem entropy_integral_congr {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (agreeOn I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), v r := by
  simp only [intervalIntegral.integral_of_le (entropy_nonneg2 I (agreeOn I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section OrderedLevels
variable {r : ℝ}

theorem quantile_scale (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scale_transfer_props ξ).importedProjectiveLevelBound I r = ξ * x.importedProjectiveLevelBound I r :=
  by
  open Pointwise in
  have e : {t | r ≤ partitionEntropy I ((x.scale_transfer_props ξ).joinAt I t)} = ξ • {t | r ≤ partitionEntropy I (x.joinAt I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', PartitionPath.joinAt, PartitionPath.scale_transfer_props, div_eq_inv_mul]
  show sSup {t | r ≤ partitionEntropy I ((x.scale_transfer_props ξ).joinAt I t)} = ξ * sSup {t | r ≤ partitionEntropy I (x.joinAt I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem quantile_lift (h : x.Adapted2 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) :
    (x.lift ϱ I).importedProjectiveLevelBound I r = ϱ + x.importedProjectiveLevelBound I r := by
  rw [quantile_eq_weight_quantile, quantile_eq_weight_quantile]
  refine quantile_eq_of_superlevel_iff fun t => ?_
  show r ≤ partitionEntropy I ((x.lift ϱ I).joinAt I t) ↔ _
  rw [join_at_lift]
  exact ((is_tail_profile_of_adapted h).le_quantile_iff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem quantile_of_single_step {a : ℝ} (h : ∀ t, x.joinAt I t = if t ≤ a then agreeOn I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) : x.importedProjectiveLevelBound I r = a := by
  rw [quantile_eq_weight_quantile]
  refine quantile_eq_of_superlevel_iff fun t => ?_
  simp only [weight3, h]
  split_ifs with ht <;> simp [ht, entropy_top, hr.1, hr.2]

theorem quantile_partition_step (h : Y.On2 I) (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) :
    (F Y).importedProjectiveLevelBound I r = if r ≤ partitionEntropy I Y then 1 else 0 := by
  rw [quantile_eq_weight_quantile]
  refine quantile_eq_of_superlevel_iff fun t => ?_
  simp only [weight3, join_at_partition_step h]
  split_ifs <;> (try rw [entropy_top]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem quantile_move {g : Equiv.Perm (Config N)} (hg : Renaming g I) : (x.move g).importedProjectiveLevelBound I = x.importedProjectiveLevelBound I := by
  funext r
  simp only [PartitionPath.importedProjectiveLevelBound, join_at_move hg, (hg.move_preserves_support_and_count (join_at_on x I _)).2]

end OrderedLevels

theorem quantile_inner_top_right (x : PartitionPath N) : quantileInner I x topPath = 0 := by
  have hz : ∀ r ∈ Ioc 0 (partitionEntropy I (agreeOn I)), x.importedProjectiveLevelBound I r * (topPath : PartitionPath N).importedProjectiveLevelBound I r = 0 :=
    fun r hr => by rw [quantile_of_single_step (a := 0) join_at_top_path hr, mul_zero]
  show ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), x.importedProjectiveLevelBound I r * (topPath : PartitionPath N).importedProjectiveLevelBound I r = 0
  rw [entropy_integral_congr hz]
  simp

theorem quantile_inner_steps_of_le (h : Y.On2 I) (le : Y ≤ Y') : quantileInner I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.On2 I := le_trans h le
  have hc : partitionEntropy I Y' ≤ partitionEntropy I Y := entropy_antitone I le
  have key : ∀ r ∈ Ioc 0 (partitionEntropy I (agreeOn I)),
      (F Y).importedProjectiveLevelBound I r * (F Y').importedProjectiveLevelBound I r = (Iic (partitionEntropy I Y')).indicator 1 r := fun r hr => by
    rw [quantile_partition_step h hr, quantile_partition_step h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), (F Y).importedProjectiveLevelBound I r * (F Y').importedProjectiveLevelBound I r = _
  rw [entropy_integral_congr key, intervalIntegral.integral_of_le (entropy_nonneg2 _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (entropy_antitone I h)),
    Real.volume_real_Ioc_of_le (entropy_nonneg2 _ _), sub_zero]

theorem weight_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') (t : ℝ) :
    weight3 (I ∪ I') (x.add x') t = weight3 I x t + weight3 I' x' t := by
  simp only [weight3, join_at_add_of_disjoint h h' hd, entropy_inf_of_disjoint_support hd (join_at_on _ _ _) (join_at_on _ _ _)]

theorem quantile_inner_self_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') :
    quantileInner (I ∪ I') (x.add x') (x.add x') = quantileInner I x x + quantileInner I' x' x' :=
  (is_tail_profile_of_adapted h).integral_quantile_sq_add (is_tail_profile_of_adapted h') (is_tail_profile_of_adapted (h.add h' hd)) (weight_add_of_disjoint h h' hd)

theorem join_at_le_of_comparable_union (h : x.Adapted2 I) (h' : x'.Adapted2 I) (hd : Disjoint I D) (hc : Comparable3 (I ∪ D) x x')
    (hD : partitionEntropy D (agreeOn D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.joinAt I s ≤ x'.joinAt I t := by
  have hxs : x.joinAt (I ∪ D) s = x.joinAt I s ⊓ agreeOn D := by simp [join_at_union_of_disjoint h hd, join_at_top_path, hs]
  have hxt : x'.joinAt (I ∪ D) t = x'.joinAt I t := by simp [join_at_union_of_disjoint h' hd, join_at_top_path, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact le_of_inf_agree_on_le_of_disjoint (join_at_on _ _ _) (join_at_on _ _ _) hd hle
  ·
    have hIE : agreeOn I ≤ agreeOn D := le_trans (le_trans (join_at_on x' I t) hle) inf_le_right
    have e := entropy_inf_of_disjoint_support hd (Y := agreeOn I) (Y' := agreeOn D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, entropy_eq_of_support_subset Finset.subset_union_left (Y := agreeOn I) le_rfl] at e
    exact absurd (by linarith) hD

theorem comparable_symm (h : Comparable3 I x x') : Comparable3 I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem quantile_inner_union_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I) (hd : Disjoint I D) (hc : Comparable3 (I ∪ D) x x') :
    quantileInner (I ∪ D) x x' = quantileInner I x x' := by
  have hPartitionEntropyNonneg : 0 ≤ partitionEntropy D (agreeOn D) := entropy_nonneg2 _ _
  have hf : ∀ s, weight3 D topPath s = if s ≤ 0 then partitionEntropy D (agreeOn D) else 0 := fun s => by
    split_ifs with hs <;> simp [weight3, join_at_top_path, hs, entropy_top]
  have hg : ∀ y : PartitionPath N, y.Adapted2 I → ∀ s, weight3 (I ∪ D) y s = weight3 I y s + weight3 D topPath s :=
    fun y hy s => by
    simp only [weight3, join_at_union_of_disjoint hy hd, entropy_inf_of_disjoint_support hd (join_at_on _ _ _) (join_at_on _ _ _)]
  have hTopPathIdentity := quantile_inner_top_right (I := D) (topPath : PartitionPath N)
  simp only [PartitionPath.quantileInner, quantile_eq_weight_quantile] at hTopPathIdentity ⊢
  have hz := is_tail_profile_of_adapted (x := topPath) (I := D) topPath_adapted
  rw [IsTailProfile.integral_quantile_mul_add_of_min_add (is_tail_profile_of_adapted h) (is_tail_profile_of_adapted h') hz hz (is_tail_profile_of_adapted (h.mono2 Finset.subset_union_left))
    (is_tail_profile_of_adapted (h'.mono2 Finset.subset_union_left)) ?_, hTopPathIdentity, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (partitionEntropy D (agreeOn D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, weight3, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [entropy_antitone I (join_at_le_of_comparable_union h h' hd hc hF hs ht)]
    | linarith [entropy_antitone I (join_at_le_of_comparable_union h' h hd (comparable_symm hc) hF ht hs)]

theorem quantile_inner_eq_of_subset (h : x.Adapted2 I) (h' : x'.Adapted2 I) (le : I ⊆ I') (hc : Comparable3 I' x x') :
    quantileInner I' x x' = quantileInner I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact quantile_inner_union_of_disjoint h h' Finset.disjoint_sdiff hc

theorem comparable_self2 (h : x.Adapted2 I) : Comparable3 I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (monotone5 h ·) (monotone5 h ·)⟩

theorem eq_top_path_of_quantile_inner_zero (h : x.Adapted2 I) (h₀ : quantileInner I x x = 0) : x = topPath := by
  obtain ⟨hp, hn⟩ := (is_tail_profile_of_adapted h).profile_of_integral_quantile_sq_zero h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : agreeOn I = x.joinAt I t := eq_of_le_of_entropy_le le_rfl (join_at_on x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, agreeOn_inf_agreeOff]
    simp [PartitionPath.topPath, PartitionPath.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← join_at_of_pos h ht', eq_of_le_of_entropy_le (join_at_on x I t) le_top (by rw [entropy_top]; exact (hp t ht').le)]
    simp [PartitionPath.topPath, PartitionPath.F, ht]

end AuxiliaryTheory.PartitionQuantiles
