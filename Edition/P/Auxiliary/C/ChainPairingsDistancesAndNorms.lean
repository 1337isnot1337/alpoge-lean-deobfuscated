/- Reading edition
Establishes pairing and distance identities for supported chains, defines their norm, and
proves squared norm additivity on disjoint supports and norm preservation under normalized
copying.
-/

module

public import P.Auxiliary.S.SupportedChainsAndWeightedCopies
import P.Auxiliary.P.PartitionPathEntropyQuantiles
import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N]

namespace PartitionPath
open PartitionQuantiles
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem ComparableOn.symm (h : ComparableOn I x x') : ComparableOn I x' x := comparable_symm h
theorem AdaptedTo.compatible_scales (h : x.AdaptedTo I) {ξ secondScale : ℝ} (hξ : 0 < ξ) (hSecondScalePos : 0 < secondScale) :
    ComparableOn I (x.rescaleTime ξ) (x.rescaleTime secondScale) :=
  ⟨h.rescaleTime hξ, h.rescaleTime hSecondScalePos, fun _ _ => (comparable_self2 h).2.2 _ _⟩
theorem AdaptedTo.compatible_zero2 (h : x.AdaptedTo I) : ComparableOn I x zeroPath :=
  ⟨h, supported_zero, fun s t => join_at_zero_path (I := I) t ▸ comparable_with_agree_on_or_top (join_at_on x I s) _⟩
theorem ComparableOn.lift' (h : ComparableOn I x x') {ϱ secondWeight : ℝ} (hRhoNonneg : 0 ≤ ϱ) (hRhoPrimeNonneg : 0 ≤ secondWeight) :
    ComparableOn I (x.lift ϱ I) (x'.lift secondWeight I) :=
  ⟨h.1.lift hRhoNonneg, h.2.1.lift hRhoPrimeNonneg, fun s t => by rw [join_at_lift, join_at_lift]; exact h.2.2 _ _⟩
theorem AdaptedTo.compatible_lifts_and_steps (h : x.AdaptedTo I) {ϱ secondWeight : ℝ} (hRhoNonneg : 0 ≤ ϱ)
    (hRhoPrimeNonneg : 0 ≤ secondWeight) :
    ComparableOn I (x.lift ϱ I) (x.lift secondWeight I) ∧ ComparableOn I (x.lift ϱ I) (F (agreeOn I)) ∧
      ComparableOn I x (negStep ⊤ I) :=
  ⟨(comparable_self2 h).lift' hRhoNonneg hRhoPrimeNonneg,
    ⟨h.lift hRhoNonneg, supported_F le_rfl, fun s t => join_at_agree_on_step (I :=
        I) t ▸ comparable_with_agree_on_or_top (join_at_on _ I s) _⟩,
    ⟨h, supported_negative_step le_top, fun s t => join_at_neg_step_top (I :=
        I) t ▸ comparable_with_agree_on_or_top (join_at_on x I s) _⟩⟩
theorem ComparableOn.lift (h : ComparableOn I x x') {ϱ : ℝ} (hRhoNonneg : 0 ≤ ϱ) :
    ComparableOn I (x.lift ϱ I) (x'.lift ϱ I) ∧ quantileDist I (x.lift ϱ I) (x'.lift ϱ I) = quantileDist I x x' := by
  refine ⟨h.lift' hRhoNonneg hRhoNonneg, congrArg Real.sqrt (PartitionQuantiles.entropy_integral_congr fun r hr => ?_)⟩
  rw [quantile_lift h.1 ϱ hr, quantile_lift h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem pairing_scale_scale (x x' : PartitionPath N) {ξ secondScale : ℝ} (hξ : 0 < ξ) (hSecondScalePos : 0 < secondScale) :
    quantileInner I (x.rescaleTime ξ) (x'.rescaleTime secondScale) = ξ * secondScale * quantileInner I x x' := by
  simp only [quantileInner, quantile_scale _ hξ, quantile_scale _ hSecondScalePos, mul_mul_mul_comm ξ _ secondScale,
    intervalIntegral.integral_const_mul]
theorem ComparableOn.rescaleTime (h : ComparableOn I x x') {ξ secondScale : ℝ} (hξ : 0 < ξ) (hSecondScalePos : 0 < secondScale) :
    ComparableOn I (x.rescaleTime ξ) (x'.rescaleTime secondScale) ∧
        quantileInner I (x.rescaleTime ξ) (x'.rescaleTime secondScale) = ξ * secondScale *
        quantileInner I x x' :=
  ⟨⟨h.1.rescaleTime hξ, h.2.1.rescaleTime hSecondScalePos, fun _ _ => h.2.2 _ _⟩, pairing_scale_scale x x' hξ hSecondScalePos⟩
theorem compatible_F_and_pairing_of_le {Y Y' : ConfigPartition N} (h : Y.DependsOnlyOn I) (le : Y ≤ Y') :
    ComparableOn I (F Y) (F Y') ∧ quantileInner I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.DependsOnlyOn I := h.trans le
  refine ⟨⟨supported_F h, supported_F h', fun s t => ?_⟩, quantile_inner_steps_of_le h le⟩
  rw [join_at_partition_step h, join_at_partition_step h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem pairing_support_independent (h : ComparableOn I x x') (h' : ComparableOn I' x x') : quantileInner I x x' = quantileInner I' x x' :=
  (quantile_inner_eq_of_subset (h.1.inter2 h'.1) (h.2.1.inter2 h'.2.1) Finset.inter_subset_left h).trans
    (quantile_inner_eq_of_subset (h.1.inter2 h'.1) (h.2.1.inter2 h'.2.1) Finset.inter_subset_right h').symm
theorem pairing_comm (I : Finset N) (x x' : PartitionPath N) : quantileInner I x x' = quantileInner I x' x := by
  simp only [quantileInner, mul_comm]
theorem dist_sq_eq_pairings (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) :
    quantileDist I x x' ^ 2 = quantileInner I x x + quantileInner I x' x' - 2 * quantileInner I x x' := by
  have := (antitone_of_adapted h).integral_sub_sq_eq (antitone_of_adapted h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [quantileDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (entropy_nonneg2 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem pairing_sq_le_mul_self (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) :
    quantileInner I x x' ^ 2 ≤ quantileInner I x x * quantileInner I x' x' :=
        (antitone_of_adapted h).integral_quantile_mul_sq_le (antitone_of_adapted h')
set_option linter.unusedVariables false in
theorem pairing_lift_left (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) {ϱ : ℝ} (hRhoNonneg : 0 ≤ ϱ) :
    quantileInner I (x.lift ϱ I) x' = ϱ * quantileInner I (F (agreeOn I)) x' + quantileInner I x x' := by
  have top := ((antitone_of_adapted (supported_F (I := I) le_rfl)).interval_integrable_quantile_mul (antitone_of_adapted h')).const_mul ϱ
  have pair := (antitone_of_adapted h).interval_integrable_quantile_mul (antitone_of_adapted h')
  simp only [← quantile_eq_weight_quantile] at top pair
  rw [quantileInner, quantileInner, quantileInner, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine PartitionQuantiles.entropy_integral_congr fun r hr => ?_
  rw [quantile_lift h ϱ hr, quantile_of_single_step join_at_agree_on_step hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem pairing_negative_step_top (h : x.AdaptedTo I) : quantileInner I (negStep ⊤ I) x = -quantileInner I (F (agreeOn I)) x := by
  rw [quantileInner, quantileInner, ← intervalIntegral.integral_neg]
  refine PartitionQuantiles.entropy_integral_congr fun r hr => ?_
  rw [quantile_of_single_step join_at_neg_step_top hr, quantile_of_single_step join_at_agree_on_step hr, neg_mul]

open Classical in
def norm (x : PartitionPath N) : ℝ := if h : x.IsFinitelyAdapted then √(quantileInner h.choose x x) else 0
theorem norm_nonneg2 (x : PartitionPath N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem AdaptedTo.norm_sq_eq_pairing (h : x.AdaptedTo I) : x.norm ^ 2 = quantileInner I x x := by
  have plus : x.IsFinitelyAdapted := ⟨I, h⟩
  rw [norm, dite_eq_left plus, pairing_support_independent (comparable_self2 plus.choose_spec) (comparable_self2 h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (entropy_nonneg2 _ _) fun _ _ => mul_self_nonneg _
theorem norm_zero2 : (zeroPath : PartitionPath N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((supported_zero (I := ∅)).norm_sq_eq_pairing.trans (quantile_inner_top_right _))
theorem IsFinitelyAdapted.norm_eq_zero_iff2 (h : x.IsFinitelyAdapted) : x.norm = 0 ↔ x = zeroPath := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => eq_zero_path_of_quantile_inner_zero h (by rw [← h.norm_sq_eq_pairing, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ norm_zero2⟩
theorem IsFinitelyAdapted.norm_scale (h : x.IsFinitelyAdapted) {ξ : ℝ} (hξ : 0 < ξ) : (x.rescaleTime ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (norm_nonneg2 _) (mul_nonneg hξ.le (norm_nonneg2 _)) two_ne_zero, (h.rescaleTime hξ).norm_sq_eq_pairing,
    pairing_scale_scale x x hξ hξ, mul_pow, h.norm_sq_eq_pairing, sq]
theorem IsFinitelyAdapted.norm_move (h : x.IsFinitelyAdapted) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.AdaptedTo (I ∪ J) := h.mono2 Finset.subset_union_left
  have hRenamingUnion : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (norm_nonneg2 _) (norm_nonneg2 _) two_ne_zero, on.norm_sq_eq_pairing,
    (on.move hRenamingUnion.move_coordinate_relations.1 hRenamingUnion.move_coordinate_relations.2).norm_sq_eq_pairing,
        quantileInner, quantileInner, quantile_move hRenamingUnion]
theorem norm_sq_add_of_disjoint (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_pairing, h.norm_sq_eq_pairing, h'.norm_sq_eq_pairing, quantile_inner_self_add_of_disjoint h h' hd]
theorem AdaptedTo.dist_scale_scale2 (h : x.AdaptedTo I) {ξ secondScale : ℝ} (hξ : 0 < ξ) (hSecondScalePos : 0 < secondScale) :
    quantileDist I (x.rescaleTime ξ) (x.rescaleTime secondScale) = |ξ - secondScale| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ quantileDist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg2 _))
    two_ne_zero, dist_sq_eq_pairings (h.rescaleTime hξ) (h.rescaleTime hSecondScalePos),
        pairing_scale_scale x x hξ hξ, pairing_scale_scale x x hSecondScalePos hSecondScalePos,
    pairing_scale_scale x x hξ hSecondScalePos, mul_pow, sq_abs, h.norm_sq_eq_pairing]
  ring
theorem AdaptedTo.dist_zero_eq_norm (h : x.AdaptedTo I) : quantileDist I x zeroPath = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ quantileDist I _ _ from Real.sqrt_nonneg _) (norm_nonneg2 _) two_ne_zero,
    dist_sq_eq_pairings h supported_zero, quantile_inner_top_right, quantile_inner_top_right, h.norm_sq_eq_pairing]
  ring

theorem norm_sq_sum_of_pairwise_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J →
    Finset N) (h : ∀ j ∈ s, (x j).AdaptedTo (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum2 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty2, norm_zero2, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).AdaptedTo (A k) := fun k hk => h k (sub hk)
    have hDisjoint7 : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [sum_insert2, norm_sq_add_of_disjoint (h j (Finset.mem_insert_self j s))
        (supported_sum_of_pairwise_disjoint s x A on (hd.subset sub)) hDisjoint7,
      ih on (hd.subset sub), Finset.sum_insert hj]
end PartitionPath

open PartitionPath in
theorem DisjointCopySystem.norm_pow_eq_norm_list_sum {m : ℕ} (c : DisjointCopySystem m) {x : Fin m → PartitionPath CoordSlot}
    (h : ∀ j, (x j).AdaptedTo (c.I j)) :
    (c.pow x).norm = (PartitionPath.listSum2 (List.ofFn x)).norm := by
  have hDisjointCopySupports : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.hDisjoint3 ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => hDisjointCopySupports k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).AdaptedTo (c.I' j k) := fun j k => (h j).move (c.move_agreeOn j k) (c.move_agreeOff j k)
  have block : ∀ j, (sum2 Finset.univ fun k => (x j).move (c.g j k).1).AdaptedTo (Finset.univ.biUnion (c.I' j)) :=
    fun j => supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have hPos6 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have hPairwiseDisjointUnions : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => hDisjointCopySupports k k' fun e => ne (congrArg Sigma.fst e)
  simp only [DisjointCopySystem.pow, list_sum_of_fn_eq_sum]
  rw [← pow_left_inj₀ (PartitionPath.norm_nonneg2 _) (PartitionPath.norm_nonneg2 _) two_ne_zero,
    norm_sq_sum_of_pairwise_disjoint _ _ _ (fun j _ => (block j).rescaleTime (hPos6 j)) hPairwiseDisjointUnions,
    norm_sq_sum_of_pairwise_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.hDisjoint7 ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsFinitelyAdapted.norm_scale ⟨_, block j⟩ (hPos6 j), mul_pow, norm_sq_sum_of_pairwise_disjoint _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => IsFinitelyAdapted.norm_move ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open PartitionPath in
theorem SystemTransform.norm_weighted_copies (W : SystemTransform) {x : PartitionPath CoordSlot} (h :
    x.IsFinitelyAdapted) : (W.weightedCopies x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.copyFiltration c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
    rw [hg x h, IsFinitelyAdapted.norm_move ⟨I, h⟩ g.2]
  have hDisjointCopySupports : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CoordSlot.copyIndex c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (CoordSlot.copyIndex_inj e).1.symm
  rw [← pow_left_inj₀ (PartitionPath.norm_nonneg2 _) (PartitionPath.norm_nonneg2 _) two_ne_zero, SystemTransform.weightedCopies,
    norm_sq_sum_of_pairwise_disjoint _ _ _ (fun c hc => (h.copyFiltration c).rescaleTime
        (W.pos c hc)) hDisjointCopySupports,
    Finset.sum_congr rfl fun c hc => by rw [IsFinitelyAdapted.norm_scale ⟨_, h.copyFiltration c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end AuxiliaryTheory
