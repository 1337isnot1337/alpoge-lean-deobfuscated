/- Reading edition
Defines step functions on ℝ with finitely many values that are locally constant from the
left, proves closure properties, and builds adapted partition paths from monotone families
agreeing on a finite block.
-/

module
public import P.Auxiliary.R.RowMixingAndBlockAgreementRelations

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.PartitionEntropy
open PartitionPathRenaming PartitionPath

structure FiniteLeftStep {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace FiniteLeftStep
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : FiniteLeftStep fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : FiniteLeftStep f) (hg : FiniteLeftStep g) (φ : α → β → γ) : FiniteLeftStep fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : FiniteLeftStep f) (φ : α → γ) : FiniteLeftStep fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem cut2 (c : ℝ) : FiniteLeftStep fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem piecewise2 {f' : ℝ → α} (hf : FiniteLeftStep f) (hf' : FiniteLeftStep f') (c : ℝ) : FiniteLeftStep fun t => if t ≤ c then f t else f' t := by
  classical
  convert (cut2 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : FiniteLeftStep f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : FiniteLeftStep fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem exists_left_constant_interval (hf : FiniteLeftStep f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end FiniteLeftStep

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {x x' : PartitionPath N} {Y Y' : ℝ → ConfigPartition N}

theorem adapted_regular (h : x.AdaptedTo I) : FiniteLeftStep x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure AdaptedPartitionPath (I : Finset N) (Y : ℝ → ConfigPartition N) : Prop where
  toBoundedStep : FiniteLeftStep Y
  mono : Monotone Y
  on : ∀ t, (Y t).DependsOnlyOn I
  low : ∃ t, Y t ≤ agreeOn I
  high : ∃ t, Y t = ⊤

def pathOfSteps (I : Finset N) (Y : ℝ → ConfigPartition N) : PartitionPath N := fun t => if t ≤ 0 then Y t ⊓ agreeOff I else Y t

private theorem is_bounded_step_path_of_steps (h : FiniteLeftStep Y) : FiniteLeftStep (pathOfSteps I Y) :=
  FiniteLeftStep.piecewise2 (h.map (· ⊓ agreeOff I)) h 0

theorem join_at_on (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.joinAt I t).DependsOnlyOn I := le_sup_right

theorem join_at_path_of_steps (h : ∀ t, (Y t).DependsOnlyOn I) : (pathOfSteps I Y).joinAt I = Y := by
  funext t
  simp only [PartitionPath.joinAt, pathOfSteps]
  split_ifs
  exacts [inf_agree_off_sup_agree_on (h t), sup_eq_left.2 (h t)]

theorem path_of_steps_join_at (h : x.AdaptedTo I) : pathOfSteps I (x.joinAt I) = x := by
  funext t
  simp only [pathOfSteps]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem admissible_join_at (h : x.AdaptedTo I) : AdaptedPartitionPath I (x.joinAt I) where
  toBoundedStep := (adapted_regular h).map (· ⊔ agreeOn I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := join_at_on x I
  low := h.low.imp fun t ht => show x t ⊔ agreeOn I ≤ agreeOn I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ agreeOn I = ⊤ by rw [ht, top_sup_eq]

theorem AdaptedPartitionPath.adapted2 (h : AdaptedPartitionPath I Y) : (pathOfSteps I Y).AdaptedTo I where
  mono s t hst := by
    simp only [pathOfSteps]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (is_bounded_step_path_of_steps h.toBoundedStep).finite
  left := (is_bounded_step_path_of_steps h.toBoundedStep).exists_left_constant_interval
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [pathOfSteps, ite_eq_left (min_le_right t 0)] using
      inf_agree_off_eq_bot_of_le ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [pathOfSteps, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [pathOfSteps, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [join_at_path_of_steps h.on, pathOfSteps, ite_eq_left ht]

theorem AdaptedPartitionPath.comp (h : AdaptedPartitionPath I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    AdaptedPartitionPath I fun t => Y (φ t) where
  toBoundedStep := h.toBoundedStep.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem AdaptedPartitionPath.inf2 (h : AdaptedPartitionPath I Y) (h' : AdaptedPartitionPath I' Y') : AdaptedPartitionPath (I ∪ I') fun t => Y t ⊓ Y' t where
  toBoundedStep := h.toBoundedStep.map₂ h'.toBoundedStep (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := inf_on_union (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      agree_on_iff.2 fun n hn => (Finset.mem_union.1 hn).elim (agree_on_iff.1 e.1 n) (agree_on_iff.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem admissible_single_interval {Z : ConfigPartition N} (h : Z.DependsOnlyOn I) (a b : ℝ) (hab : a ≤ b) :
    AdaptedPartitionPath I fun t => if t ≤ a then agreeOn I else if t ≤ b then Z else ⊤ where
  toBoundedStep := (FiniteLeftStep.const _).piecewise2 ((FiniteLeftStep.const _).piecewise2 (FiniteLeftStep.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show agreeOn I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem filtration_eq_of_steps (Z : ConfigPartition N) (I : Finset N) :
    F Z = pathOfSteps I fun t => if t ≤ 0 then agreeOn I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [PartitionPath.F, pathOfSteps]
  split_ifs <;> first | rfl | exact agreeOn_inf_agreeOff.symm

theorem neg_step_eq_path_of_steps (Z : ConfigPartition N) (I : Finset N) :
    negStep Z I = pathOfSteps I fun t => if t ≤ -1 then agreeOn I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [PartitionPath.negStep, pathOfSteps]
  split_ifs <;> first | rfl | exact agreeOn_inf_agreeOff.symm | linarith

theorem eq_shifted_expansion (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : x.lift ϱ I = pathOfSteps I fun t => x.joinAt I (t - ϱ) :=
  rfl

theorem div_nonpos_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem scale_path_of_steps {ξ : ℝ} (hξ : 0 < ξ) : (pathOfSteps I Y).rescaleTime ξ = pathOfSteps I fun t => Y (t / ξ) := by
  funext t
  simp only [PartitionPath.rescaleTime, pathOfSteps, div_nonpos_iff_of_pos hξ]

theorem add_path_of_steps (h : ∀ t, (Y t).DependsOnlyOn I) (h' : ∀ t, (Y' t).DependsOnlyOn I') (hd : Disjoint I I') :
    (pathOfSteps I Y).add (pathOfSteps I' Y') = pathOfSteps (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [PartitionPath.add, pathOfSteps]
  split_ifs
  exacts [sup_restrictions_of_disjoint (h t) (h' t) hd, rfl]

theorem move_path_of_steps {g : Equiv.Perm (Config N)} (h : (agreeOff I).move g = agreeOff I') :
    (pathOfSteps I Y).move g = pathOfSteps I' fun t => (Y t).move g := by
  funext t
  simp only [PartitionPath.move, pathOfSteps]
  split_ifs
  exacts [by rw [← h]; exact (moveOrderIso g).map_inf _ _, rfl]

theorem AdaptedPartitionPath.move (h : AdaptedPartitionPath I Y) {g : Equiv.Perm (Config N)} (hg : (agreeOn I).move g = agreeOn I') :
    AdaptedPartitionPath I' fun t => (Y t).move g where
  toBoundedStep := h.toBoundedStep.map (ConfigPartition.move g)
  mono := (monotone_move g).comp h.mono
  on t := show agreeOn I' ≤ _ by rw [← hg]; exact monotone_move g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact monotone_move g ht
  high := h.high.imp fun t ht => by rw [ht, move_top]

theorem add_eq_path_of_steps_inf (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    x.add x' = pathOfSteps (I ∪ I') fun t => x.joinAt I t ⊓ x'.joinAt I' t :=
  by rw [← add_path_of_steps (join_at_on x I) (join_at_on x' I') hd, path_of_steps_join_at h, path_of_steps_join_at h']

theorem adapted_inter (h : x.AdaptedTo I) (h' : x.AdaptedTo I') : x.AdaptedTo (I ∩ I') :=
  { h with
    pos := fun t ht => on_inter (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (hIndexJ : x.AdaptedTo J) : StableUnderMixRows J (x t) ∧ x t ≤ agreeOff J := by
        rw [hIndexJ.neg t ht]; exact ⟨independent_inf_agree_off (join_at_on x J t), inf_le_right⟩
      exact ((b h).1.inter2 (b h').1).eq_sup_agree_on_inf_agree_off (le_agree_off_inter (b h).2 (b h').2) }

end AuxiliaryTheory.PartitionEntropy
