/- Reading edition
Studies quantile inner products and distances between comparable adapted partition paths,
proves scaling, lifting, symmetry and Cauchy–Schwarz identities, and defines a norm that
is additive in squares over disjoint supports.
-/

module
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
import P.Auxiliary.P.PartitionQuantileInnerProduct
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

private lemma quantile_finest_eq_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (agreeOn I))) : (F (agreeOn I)).importedProjectiveLevelBound I r = 1 := by
  rw [quantile_partition_step le_rfl hr]; simp [hr.2]

private lemma topPath_eq_zero_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (agreeOn I))) : (topPath : PartitionPath N).importedProjectiveLevelBound I r = 0 := by
  rw [topPath, quantile_partition_step le_top hr, entropy_top]; simp [not_le.2 hr.1]

private lemma quantile_negStep_top_eq_neg_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (agreeOn I))) : (negStep ⊤ I).importedProjectiveLevelBound I r = -1 := by
  have e := quantile_lift (supported_negative_step (I := I) le_top) 1 hr
  rw [lift_one_negative_step_top, topPath_eq_zero_of_mem_Ioc hr] at e
  linarith

private lemma selfPairing_nonneg (I : Finset N) (x : PartitionPath N) : 0 ≤ quantileInner I x x :=
  intervalIntegral.integral_nonneg (entropy_nonneg2 _ _) fun _ _ => mul_self_nonneg _

theorem Comparable3.symm (h : Comparable3 I x x') : Comparable3 I x' x := comparable_symm h

theorem Adapted2.compatible_scales (h : x.Adapted2 I) {ξ compositeMap : ℝ} (hξ : 0 < ξ) (hCombinedPos : 0 < compositeMap) :
    Comparable3 I (x.scale_transfer_props ξ) (x.scale_transfer_props compositeMap) :=
  ⟨h.scale_transfer_props hξ, h.scale_transfer_props hCombinedPos, fun s t =>
    (le_total (s / ξ) (t / compositeMap)).imp (fun e => monotone5 h e) fun e => monotone5 h e⟩

theorem Adapted2.compatible_zero2 (h : x.Adapted2 I) : Comparable3 I x topPath :=
  ⟨h, topPath_adapted, fun s t => by rw [join_at_top_path]; exact comparable_with_agree_on_or_top (join_at_on x I s) _⟩

theorem Comparable3.lift' (h : Comparable3 I x x') {ϱ secondWeight : ℝ} (hGammaLe10 : 0 ≤ ϱ) (hRhoLe9 : 0 ≤ secondWeight) :
    Comparable3 I (x.lift ϱ I) (x'.lift secondWeight I) :=
  ⟨h.1.lift hGammaLe10, h.2.1.lift hRhoLe9, fun s t => by rw [join_at_lift, join_at_lift]; exact h.2.2 _ _⟩

theorem Adapted2.compatible_lifts_and_steps (h : x.Adapted2 I) {ϱ secondWeight : ℝ} (hGammaLe10 : 0 ≤ ϱ) (hRhoLe9 : 0 ≤ secondWeight) :
    Comparable3 I (x.lift ϱ I) (x.lift secondWeight I) ∧ Comparable3 I (x.lift ϱ I) (F (agreeOn I)) ∧
      Comparable3 I x (negStep ⊤ I) :=
  ⟨comparable_self2 h |>.lift' hGammaLe10 hRhoLe9,
    ⟨h.lift hGammaLe10, supported_F le_rfl, fun s t => by rw [join_at_agree_on_step]; exact comparable_with_agree_on_or_top (join_at_on _ I s) _⟩,
    ⟨h, supported_negative_step le_top, fun s t => by rw [join_at_neg_step_top]; exact comparable_with_agree_on_or_top (join_at_on x I s) _⟩⟩

theorem Comparable3.lift (h : Comparable3 I x x') {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    Comparable3 I (x.lift ϱ I) (x'.lift ϱ I) ∧ quantileDist I (x.lift ϱ I) (x'.lift ϱ I) = quantileDist I x x' := by
  refine ⟨h.lift' hGammaLe10 hGammaLe10, ?_⟩
  unfold quantileDist
  rw [entropy_integral_congr fun r hr => by rw [quantile_lift h.1 ϱ hr, quantile_lift h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem pairing_scale_scale (x x' : PartitionPath N) {ξ compositeMap : ℝ} (hξ : 0 < ξ) (hCombinedPos : 0 < compositeMap) :
    quantileInner I (x.scale_transfer_props ξ) (x'.scale_transfer_props compositeMap) = ξ * compositeMap * quantileInner I x x' := by
  simp only [quantileInner, quantile_scale _ hξ, quantile_scale _ hCombinedPos, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem Comparable3.scale_transfer_props (h : Comparable3 I x x') {ξ compositeMap : ℝ} (hξ : 0 < ξ) (hCombinedPos : 0 < compositeMap) :
    Comparable3 I (x.scale_transfer_props ξ) (x'.scale_transfer_props compositeMap) ∧ quantileInner I (x.scale_transfer_props ξ) (x'.scale_transfer_props compositeMap) = ξ * compositeMap * quantileInner I x x' :=
  ⟨⟨h.1.scale_transfer_props hξ, h.2.1.scale_transfer_props hCombinedPos, fun s t => h.2.2 (s / ξ) (t / compositeMap)⟩, pairing_scale_scale x x' hξ hCombinedPos⟩

theorem compatible_F_and_pairing_of_le {Y Y' : CoordIndex N} (h : Y.On2 I) (le : Y ≤ Y') :
    Comparable3 I (F Y) (F Y') ∧ quantileInner I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.On2 I := le_trans h le
  refine ⟨⟨supported_F h, supported_F h', fun s t => ?_⟩, quantile_inner_steps_of_le h le⟩
  rw [join_at_partition_step h, join_at_partition_step h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem pairing_support_independent (h : Comparable3 I x x') (h' : Comparable3 I' x x') : quantileInner I x x' = quantileInner I' x x' := by
  have hx := h.1.inter2 h'.1
  have hx' := h.2.1.inter2 h'.2.1
  rw [quantile_inner_eq_of_subset hx hx' Finset.inter_subset_left h, quantile_inner_eq_of_subset hx hx' Finset.inter_subset_right h']

theorem pairing_comm (I : Finset N) (x x' : PartitionPath N) : quantileInner I x x' = quantileInner I x' x := by
  simp only [quantileInner]; congr 1; ext r; ring

private lemma quantileInner_eq_integral_quantiles (I : Finset N) (x x' : PartitionPath N) :
    quantileInner I x x' = ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), quantile (weight3 I x) r * quantile (weight3 I x') r := by
  simp only [quantileInner, quantile_eq_weight_quantile]

theorem dist_sq_eq_pairings (h : x.Adapted2 I) (h' : x'.Adapted2 I) :
    quantileDist I x x' ^ 2 = quantileInner I x x + quantileInner I x' x' - 2 * quantileInner I x x' := by
  rw [quantileDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (entropy_nonneg2 _ _) fun _ _ => sq_nonneg _)]
  simp only [quantileInner_eq_integral_quantiles, quantile_eq_weight_quantile]
  have := (is_tail_profile_of_adapted h).integral_sub_sq_eq (is_tail_profile_of_adapted h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem pairing_sq_le_mul_self (h : x.Adapted2 I) (h' : x'.Adapted2 I) :
    quantileInner I x x' ^ 2 ≤ quantileInner I x x * quantileInner I x' x' := by
  simp only [quantileInner_eq_integral_quantiles]; exact (is_tail_profile_of_adapted h).integral_quantile_mul_sq_le (is_tail_profile_of_adapted h')

set_option linter.unusedVariables false in
theorem pairing_lift_left (h : x.Adapted2 I) (h' : x'.Adapted2 I) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    quantileInner I (x.lift ϱ I) x' = ϱ * quantileInner I (F (agreeOn I)) x' + quantileInner I x x' := by
  have e : quantileInner I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I),
      (ϱ * ((F (agreeOn I)).importedProjectiveLevelBound I r * x'.importedProjectiveLevelBound I r) + x.importedProjectiveLevelBound I r * x'.importedProjectiveLevelBound I r) := by
    unfold quantileInner
    exact entropy_integral_congr fun r hr => by rw [quantile_lift h ϱ hr, quantile_finest_eq_one hr]; ring
  have i₁ := (is_tail_profile_of_adapted (supported_F (I := I) le_rfl)).interval_integrable_quantile_mul (is_tail_profile_of_adapted h')
  have i₂ := (is_tail_profile_of_adapted h).interval_integrable_quantile_mul (is_tail_profile_of_adapted h')
  simp only [← quantile_eq_weight_quantile] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem pairing_negative_step_top (h : x.Adapted2 I) : quantileInner I (negStep ⊤ I) x = -quantileInner I (F (agreeOn I)) x := by
  unfold quantileInner
  rw [← intervalIntegral.integral_neg]
  exact entropy_integral_congr fun r hr => by rw [quantile_negStep_top_eq_neg_one hr, quantile_finest_eq_one hr]; ring

open Classical in
def norm (x : PartitionPath N) : ℝ := if h : x.IsAdapted2 then √(quantileInner h.choose x x) else 0

theorem norm_nonneg2 (x : PartitionPath N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem Adapted2.norm_sq_eq_pairing (h : x.Adapted2 I) : x.norm ^ 2 = quantileInner I x x := by
  have hp : x.IsAdapted2 := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (selfPairing_nonneg _ _)]
  exact pairing_support_independent (comparable_self2 hp.choose_spec) (comparable_self2 h)

private lemma norm_eq_of_sq_eq_sq {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (norm_nonneg2 x), e, Real.sqrt_sq hb]

theorem norm_zero2 : (topPath : PartitionPath N).norm = 0 :=
  norm_eq_of_sq_eq_sq le_rfl <| by rw [(topPath_adapted (I := (∅ : Finset N))).norm_sq_eq_pairing, quantile_inner_top_right]; ring

theorem IsAdapted2.norm_eq_zero_iff2 (h : x.IsAdapted2) : x.norm = 0 ↔ x = topPath := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => eq_top_path_of_quantile_inner_zero hI ?_, fun e => e ▸ norm_zero2⟩
  rw [← hI.norm_sq_eq_pairing, h0]; ring

theorem IsAdapted2.norm_scale (h : x.IsAdapted2) {ξ : ℝ} (hξ : 0 < ξ) : (x.scale_transfer_props ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine norm_eq_of_sq_eq_sq (mul_nonneg hξ.le (norm_nonneg2 _)) ?_
  rw [(hI.scale_transfer_props hξ).norm_sq_eq_pairing, pairing_scale_scale _ _ hξ hξ, mul_pow, hI.norm_sq_eq_pairing]; ring

theorem IsAdapted2.norm_move (h : x.IsAdapted2) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hSupportJ⟩ := hg
  have hK := hSupportJ.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.mono2 (Finset.subset_union_left (s₂ := J))
  refine norm_eq_of_sq_eq_sq (norm_nonneg2 _) ?_
  rw [(hx.move hK.agreeOn_move.1 hK.agreeOn_move.2).norm_sq_eq_pairing, hx.norm_sq_eq_pairing]
  simp only [quantileInner, quantile_move hK]

theorem norm_sq_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_pairing, quantile_inner_self_add_of_disjoint h h' hd, h.norm_sq_eq_pairing, h'.norm_sq_eq_pairing]

theorem Adapted2.dist_scale_scale2 (h : x.Adapted2 I) {ξ compositeMap : ℝ} (hξ : 0 < ξ) (hCombinedPos : 0 < compositeMap) :
    quantileDist I (x.scale_transfer_props ξ) (x.scale_transfer_props compositeMap) = |ξ - compositeMap| * x.norm := by
  have e : quantileDist I (x.scale_transfer_props ξ) (x.scale_transfer_props compositeMap) = √((ξ - compositeMap) ^ 2 * quantileInner I x x) := by
    simp only [quantileDist, quantileInner, quantile_scale _ hξ, quantile_scale _ hCombinedPos, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.norm_sq_eq_pairing, Real.sqrt_sq (norm_nonneg2 _)]

theorem Adapted2.dist_zero_eq_norm (h : x.Adapted2 I) : quantileDist I x topPath = x.norm := by
  rw [← Real.sqrt_sq (norm_nonneg2 x), h.norm_sq_eq_pairing, quantileDist, quantileInner]
  congr 1
  exact entropy_integral_congr fun r hr => by rw [topPath_eq_zero_of_mem_Ioc hr]; ring

theorem norm_sq_sum_of_pairwise_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).Adapted2 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum2 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty2, norm_zero2]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).Adapted2 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [sum_insert2, norm_sq_add_of_disjoint (h j (Finset.mem_insert_self _ _)) (supported_sum_of_pairwise_disjoint s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end PartitionPath

open PartitionPath in
theorem DisjointCopySystem.norm_pow_eq_norm_list_sum {m : ℕ} (c : DisjointCopySystem m) {x : Fin m → PartitionPath CoordSlot}
    (h : ∀ j, (x j).Adapted2 (c.I j)) :
    (c.pow x).norm = (PartitionPath.listSum2 (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).Adapted2 (c.I' j k) := fun j k => (h j).move (c.exists_uniform_gram_eq j k) (c.hMove4 j k)
  have hB : ∀ j, (sum2 Finset.univ fun k => (x j).move (c.g j k).1).Adapted2 (Finset.univ.biUnion (c.I' j)) := fun j =>
    supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.hDisjoint3 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine norm_eq_of_sq_eq_sq (norm_nonneg2 _) ?_
  simp only [DisjointCopySystem.pow, list_sum_of_fn_eq_sum]
  rw [norm_sq_sum_of_pairwise_disjoint _ _ _ (fun j _ => (hB j).scale_transfer_props (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.hDisjoint3 fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sq_sum_of_pairwise_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.hDisjoint7 hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hQCastNeZero : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [IsAdapted2.norm_scale ⟨_, hB j⟩ (hq j), mul_pow, norm_sq_sum_of_pairwise_disjoint _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.hDisjoint3 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [IsAdapted2.norm_move ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open PartitionPath in
theorem SystemTransform.norm_weighted_copies (W : SystemTransform) {x : PartitionPath CoordSlot} (h : x.IsAdapted2) : (W.weightedCopies x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.copyFiltration c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
    rw [hg x hI]; exact IsAdapted2.norm_move ⟨I, hI⟩ g.2
  refine norm_eq_of_sq_eq_sq (norm_nonneg2 _) ?_
  rw [SystemTransform.weightedCopies, norm_sq_sum_of_pairwise_disjoint _ _ (fun c => I.image (CoordSlot.copyIndex c)) (fun c hc => (hI.copyFiltration c).scale_transfer_props (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (CoordSlot.copyIndex_inj e).1.symm]
  calc ∑ c ∈ W.s, ((x.copyFiltration c).scale_transfer_props (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [IsAdapted2.norm_scale ⟨_, hI.copyFiltration c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end AuxiliaryTheory
