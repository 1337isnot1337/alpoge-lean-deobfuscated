/- Reading edition
Controls pullback distances using disagreement probabilities and proves convergence of
entropy and quantile inner products under binary approximations that also approximate
renamings.
-/

module

public import P.Auxiliary.D.DyadicApproximationOfConfigurations
public import P.Auxiliary.I.IntegratedPartitionEntropyDistance

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.DyadicApproximation
open PartitionPath FiniteEntropy
set_option warn.classDefReducibility false

section ImportedGeneralCase
variable {N N' : Type} [SizedIndex N] [DecidableEq N] [SizedIndex N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : PartitionPath N} {A A' : Config N' → Config N}

def pullbackPath (A : Config N' → Config N) (x : PartitionPath N) : PartitionPath N' := cut2 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem comap_mono2 (A : Config N' → Config N) : Monotone (Setoid.comap A : CoordIndex N → CoordIndex N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem pullback_chain_and_adapted (h : x.Adapted2 I) (hA : agreeOn J ≤ Setoid.comap A (agreeOn I)) :
    (pullbackPath A x).ImportedChain ∧ (pullbackPath A x).Adapted2 J := by
  refine cut_out_chain_and_adapted ((comap_mono2 A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (comap_mono2 A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem restrict_extend2 (I : Finset N) (b : (n : I) → Fin (SizedIndex.size (n : N))) :
    (fun n : I => extend2 I b n) = b := funext fun n => dite_eq_left n.2

theorem agree_on_extend_iff {ω : Config N} {b : (n : I) → Fin (SizedIndex.size (n : N))} :
    agreeOn I ω (extend2 I b) ↔ (fun n : I => ω n) = b := by
  rw [agreeOn, Setoid.ker_def, restrict_extend2]

theorem agree_on_extend_restrict (I : Finset N) (ω : Config N) : agreeOn I ω (extend2 I fun n => ω n) :=
  agree_on_extend_iff.2 rfl

omit [DecidableEq N] in
theorem entropy_comap_eq_quotient_entropy (J : Finset N') (A : Config N' → Config N) (Y : CoordIndex N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend2 J a)) := by
  rw [entropy_eq_quotient_entropy]
  exact entropy_eq_of_same_fibers fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem entropy_comap_inf_sub_eq_conditional (J : Finset N') (A A' : Config N' → Config N) (Y : CoordIndex N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      conditionalEntropy (fun a => Quotient.mk Y (A (extend2 J a))) fun a => Quotient.mk Y (A' (extend2 J a)) := by
  rw [conditionalEntropy, entropy_comap_eq_quotient_entropy J A', entropy_eq_quotient_entropy]
  congr 1
  refine entropy_eq_of_same_fibers fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem entropy_gap_comap_small_of_mismatch (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Config N' → Config N) (Y : CoordIndex N), Y.On2 I → finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' ω)) ≤ δ →
      importedHeightGapProof J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := conditional_entropy_small_of_mismatch (Fintype.card ((n : I) → Fin (SizedIndex.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have cellsFromWires : ∀ A A' : Config N' → Config N, finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, entropy_comap_inf_sub_eq_conditional]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extend2 I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (agree_on_extend_restrict I _))).symm⟩)
      ((prob_mono fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := cellsFromWires A A' hp
  have h₂ := cellsFromWires A' A ((prob_mono fun a ne e => ne ((agreeOn I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [importedHeightGapProof]
  linarith

theorem dist_pullback_small_of_mismatch (m : PointModel N') (h : x.Adapted2 I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Config N' → Config N), agreeOn J ≤ Setoid.comap A (agreeOn I) → agreeOn J ≤ Setoid.comap A' (agreeOn I) →
      finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' ω)) ≤ δ → dist (m.F (pullbackPath A x)) (m.F (pullbackPath A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := entropy_gap_comap_small_of_mismatch (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_of_agree_after m (pullback_chain_and_adapted h hA).1 (pullback_chain_and_adapted h hA').1 (pullback_chain_and_adapted h hA).2 (pullback_chain_and_adapted h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [pullbackPath, pullbackPath, cut_out_in_weight_of_pos _ (pos.trans ht), cut_out_in_weight_of_pos _ (pos.trans ht), this]
    rfl
  · rw [pullbackPath, pullbackPath, cut_out_in_weight_of_pos _ ht, cut_out_in_weight_of_pos _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem move_pullback_path (A : Config N' → Config N) (g : Equiv.Perm (Config N')) (x : PartitionPath N) :
    (pullbackPath A x).move g = pullbackPath (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [PartitionPath.move, pullbackPath, cut2, ht, ite_true]
    exact (PartitionPathRenaming.moveOrderIso g).map_bot
  · rw [PartitionPath.move, pullbackPath, pullbackPath, cut_out_in_weight_of_pos _ ht, cut_out_in_weight_of_pos _ ht]; rfl

theorem entropy_comap_le_log_card (J : Finset N') (A : Config N' → Config N) {Y : CoordIndex N} (hY : Y.On2 I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (SizedIndex.size (n : N)))) := by
  rw [entropy_comap_eq_quotient_entropy]
  refine (entropy_le_of_determined (Z := fun a (n : I) => A (extend2 J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact entropy_le_log_card _

theorem quantile_inner_eq_integral_sup (hx : x.ImportedChain) (h : x.Adapted2 I) {x' : PartitionPath N} (hx' : x'.ImportedChain) (h' : x'.Adapted2 I) {L : ℝ}
    (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    quantileInner I x x' = ∫ r in Set.Ioc 0 L, sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → partitionEntropy I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : four_point_height_bound I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => entropy_antitone I (h.pos t ht), quantileInner,
    intervalIntegral.integral_of_le (entropy_nonneg2 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [clamped_floor_eq_of_no_mismatch hx h hr.1, clamped_floor_eq_of_no_mismatch hx' h' hr.1]

theorem entropy_superlevel_sup_antitone (h : x.Adapted2 I) : AntitoneOn (fun r => sSup (four_point_height_bound I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (entropy_superlevel_bdd_above h hr) ⟨ht.1, le.trans ht.2⟩) (entropy_superlevel_sup_nonneg r)

theorem entropy_superlevel_sup_le_top_time (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (four_point_height_bound I x r) ≤ T := Real.sSup_le (fun _ ht => entropy_superlevel_le_top_time h hT hr ht) h₀

theorem exists_renaming_mismatch_le_sum_abs (A : Config N' → Config N) (hA' : agreeOn J ≤ Setoid.comap A' (agreeOn I)) :
    ∃ h, Renaming h J ∧ finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (SizedIndex.size (n : N)), |prob (fun a => (fun n : I => A (extend2 J a) n) = b) -
        prob fun a => (fun n : I => A' (extend2 J a) n) = b| := by
  obtain ⟨e, he⟩ := exists_perm_mismatch_le_sum_abs (fun a (n : I) => A (extend2 J a) n) fun a (n : I) => A' (extend2 J a) n
  obtain ⟨h, reindex2, hh⟩ := exists_renaming_of_perm J e
  have key : ∀ a, ¬ agreeOn I (A (extend2 J a)) (A' (h (extend2 J a))) →
      (fun n : I => A' (extend2 J (e a)) n) ≠ fun n : I => A (extend2 J a) n := fun a ne eq => by
    have h₁ : agreeOn J (h (extend2 J a)) (extend2 J (e a)) :=
      agree_on_extend_iff.2 (funext fun n => by rw [hh, restrict_extend2])
    have h₂ : agreeOn I (A' (extend2 J (e a))) (A (extend2 J a)) := eq
    exact ne ((agreeOn I).symm ((agreeOn I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, reindex2.inv2, (prob_mono key).trans he⟩
end ImportedGeneralCase

variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

theorem pull_eq_reindexed_stack (k : ℕ) (x : PartitionPath CoordSlot) : x.pull k = pullbackPath (CoordSlot.approx k) x := rfl

theorem pull_chain_and_adapted (k : ℕ) (h : x.Adapted2 I) : (x.pull k).ImportedChain ∧ (x.pull k).Adapted2 (CoordSlot.bitIndices k I) :=
  pullback_chain_and_adapted h (agreeOn_le_comap_approx subset_rfl)

theorem tendsto_approx_config_prob (I : Finset CoordSlot) (b : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    Tendsto (fun k => prob fun a => (fun n : I => CoordSlot.approx k (extend2 (CoordSlot.bitIndices k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) :=
  (tendsto_prob_agreeOn I (extend2 I b)).congr fun _ => prob_congr fun _ => agree_on_extend_iff

theorem tendsto_renamed_approx_config_prob {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I)
    (b : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    Tendsto (fun k => prob fun a => (fun n : I => g.symm (CoordSlot.approx k (extend2 (CoordSlot.bitIndices k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) := by
  refine (tendsto_prob_agreeOn I (g (extend2 I b))).congr fun k => prob_congr fun a => .trans ?_ agree_on_extend_iff
  exact ⟨fun e => by simpa using hg.inv2.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_entropy_comap_approx {Y : CoordIndex CoordSlot} (hY : Y.On2 I) :
    Tendsto (fun k => partitionEntropy (CoordSlot.bitIndices k I) (Setoid.comap (CoordSlot.approx k) Y)) atTop (𝓝 (partitionEntropy I Y)) := by
  rw [entropy_eq_quotient_entropy I Y]
  refine (tendsto_entropy_of_rare_nonzero _ (tendsto_approx_config_prob I) fun b => Quotient.mk Y (extend2 I b)).congr fun k => ?_
  rw [entropy_comap_eq_quotient_entropy]
  congr 1
  exact funext fun a => (Quotient.sound (hY (agree_on_extend_restrict I _))).symm

theorem eventually_pull_superlevel_eq (h : x.Adapted2 I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, four_point_height_bound (CoordSlot.bitIndices k I) (x.pull k) r = four_point_height_bound I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, CoordIndex.On2 Y I →
      (r ≤ partitionEntropy (CoordSlot.bitIndices k I) (Setoid.comap (CoordSlot.approx k) Y) ↔ r ≤ partitionEntropy I Y) := fun Y hY => by
    by_cases on : CoordIndex.On2 Y I
    · rcases lt_or_gt_of_ne (show r ≠ partitionEntropy I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_entropy_comap_approx on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_entropy_comap_approx on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k hGenerated => absurd hGenerated on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_eq_reindexed_stack, pullbackPath, cut_out_in_weight_of_pos _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem exists_typeClass_lower_bound (h : x.Adapted2 I) (h' : x'.Adapted2 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_quantileInner_pull (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : x.Adapted2 I) (h' : x'.Adapted2 I) :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k)) atTop (𝓝 (quantileInner I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))
  obtain ⟨T, hT, top, top'⟩ := exists_typeClass_lower_bound h h'
  have bound : ∀ {y : PartitionPath CoordSlot}, y.Adapted2 I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (four_point_height_bound (CoordSlot.bitIndices k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (entropy_superlevel_sup_nonneg r)]
    exact entropy_superlevel_sup_le_top_time (pull_chain_and_adapted k hy).2.mono hT.le (by rw [pull_eq_reindexed_stack, pullbackPath, cut_out_in_weight_of_pos _ hT, e]; rfl) hr
  have measurable_coe_real : ∀ {y : PartitionPath CoordSlot}, y.Adapted2 I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (four_point_height_bound (CoordSlot.bitIndices k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((entropy_superlevel_sup_antitone (pull_chain_and_adapted k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [quantile_inner_eq_integral_sup (L := L) hx h hx' h' fun t ht => entropy_comap_le_log_card I id (h.pos t ht)]
  simp only [fun k => quantile_inner_eq_integral_sup (L := L) (pull_chain_and_adapted k h).1 (pull_chain_and_adapted k h).2 (pull_chain_and_adapted k h').1
    (pull_chain_and_adapted k h').2 fun t ht => by rw [pull_eq_reindexed_stack, pullbackPath, cut_out_in_weight_of_pos _ ht]; exact entropy_comap_le_log_card _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (measurable_coe_real h k).mul (measurable_coe_real h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (partitionEntropy I)).union (h'.finite.image (partitionEntropy I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [eventually_pull_superlevel_eq h hr.1, eventually_pull_superlevel_eq h' hr.2] with k e e'
    rw [e, e']

theorem exists_binary_renamings_approx {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (Config BinaryIndex), (∀ k, Renaming (h k) (CoordSlot.bitIndices k I)) ∧
      Tendsto (fun k => finiteProb (CoordSlot.bitIndices k I) fun ω =>
        ¬ agreeOn I (g.symm (CoordSlot.approx k ω)) (CoordSlot.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h reindex2 le using fun k => exists_renaming_mismatch_le_sum_abs (g.symm ∘ CoordSlot.approx k)
    (agreeOn_le_comap_approx (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_renamed_approx_config_prob hg b).sub (tendsto_approx_config_prob I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, reindex2, squeeze_zero (fun k => prob_nonneg _) le lim⟩

end AuxiliaryTheory.DyadicApproximation
