/- Reading edition
Characterizes adapted partition paths through monotone finite-range functions constant
locally from the left and derives formulas for shifts, scaling, disjoint addition, and
permutations.
-/

module

public import P.Auxiliary.C.ConfigurationMixingAndPartitionSupport

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.PartitionPathTheory
open PartitionPathRenaming PartitionPath

structure FiniteLeftStep {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace FiniteLeftStep
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : FiniteLeftStep fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : FiniteLeftStep f) (hg : FiniteLeftStep g) (φ : α → β → γ) : FiniteLeftStep fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : FiniteLeftStep f) (φ : α → γ) : FiniteLeftStep fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem cut2 (c : ℝ) : FiniteLeftStep fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem ite2 {f' : ℝ → α} (hf : FiniteLeftStep f) (hf' : FiniteLeftStep f') (c : ℝ) : FiniteLeftStep fun t => if t ≤ c then f t else f' t := by
  classical
  convert (cut2 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : FiniteLeftStep f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : FiniteLeftStep fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem exists_left_constant_interval (hf : FiniteLeftStep f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end FiniteLeftStep

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {x x' : PartitionPath N} {Y Y' : ℝ → ConfigPartition N}

theorem finiteLeftStep_of_adapted (h : x.AdaptedTo I) : FiniteLeftStep x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure AdmissibleStepFunction (I : Finset N) (Y : ℝ → ConfigPartition N) : Prop where
  toFiniteLeftStep : FiniteLeftStep Y
  mono : Monotone Y
  on : ∀ t, (Y t).DependsOnlyOn I
  low : ∃ t, Y t ≤ agreeOn I
  high : ∃ t, Y t = ⊤

def pathOfSteps (I : Finset N) (Y : ℝ → ConfigPartition N) : PartitionPath N := fun t => if t ≤ 0 then Y t ⊓ agreeOff I else Y t

theorem join_at_on (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.joinAt I t).DependsOnlyOn I := le_sup_right

theorem join_at_path_of_steps (h : ∀ t, (Y t).DependsOnlyOn I) : (pathOfSteps I Y).joinAt I = Y := by
  funext t
  rw [PartitionPath.joinAt, pathOfSteps]
  split_ifs
  exacts [inf_agree_off_sup_agree_on (h t), sup_eq_left.2 (h t)]

theorem path_of_steps_join_at (h : x.AdaptedTo I) : pathOfSteps I (x.joinAt I) = x := by
  funext t
  rw [pathOfSteps]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem admissible_join_at (h : x.AdaptedTo I) : AdmissibleStepFunction I (x.joinAt I) where
  toFiniteLeftStep := (finiteLeftStep_of_adapted h).map (· ⊔ agreeOn I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := join_at_on x I
  low := h.low.imp fun t ht => by rw [PartitionPath.joinAt, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [PartitionPath.joinAt, ht, top_sup_eq]

theorem AdmissibleStepFunction.adapted_path_of_steps (h : AdmissibleStepFunction I Y) : (pathOfSteps I Y).AdaptedTo I := by
  have hFiniteLeftStep : FiniteLeftStep (pathOfSteps I Y) := (h.toFiniteLeftStep.map (· ⊓ agreeOff I)).ite2 h.toFiniteLeftStep 0
  refine ⟨fun s t st => ?_, hFiniteLeftStep.finite, hFiniteLeftStep.exists_left_constant_interval, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [pathOfSteps, pathOfSteps]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (inf_agree_off_eq_bot_of_le ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [pathOfSteps, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [join_at_path_of_steps h.on, pathOfSteps, ite_eq_left ht]

theorem AdmissibleStepFunction.comp (h : AdmissibleStepFunction I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    AdmissibleStepFunction I fun t => Y (φ t) :=
  ⟨h.toFiniteLeftStep.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem AdmissibleStepFunction.inf2 (h : AdmissibleStepFunction I Y) (h' : AdmissibleStepFunction I' Y') : AdmissibleStepFunction (I ∪ I') fun t => Y t ⊓ Y' t where
  toFiniteLeftStep := h.toFiniteLeftStep.map₂ h'.toFiniteLeftStep (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := inf_on_union (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => agree_on_iff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [agree_on_iff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      agree_on_iff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem admissible_single_interval {Z : ConfigPartition N} (h : Z.DependsOnlyOn I) (a b : ℝ) (hab : a ≤ b) :
    AdmissibleStepFunction I fun t => if t ≤ a then agreeOn I else if t ≤ b then Z else ⊤ where
  toFiniteLeftStep := (FiniteLeftStep.const _).ite2 ((FiniteLeftStep.const _).ite2 (FiniteLeftStep.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem F_eq_step_path (Z : ConfigPartition N) (I : Finset N) :
    F Z = pathOfSteps I fun t => if t ≤ 0 then agreeOn I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, pathOfSteps]
  split_ifs
  exacts [agreeOn_inf_agreeOff.symm, rfl, rfl]

theorem neg_step_eq_path_of_steps (Z : ConfigPartition N) (I : Finset N) :
    negStep Z I = pathOfSteps I fun t => if t ≤ -1 then agreeOn I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [negStep, pathOfSteps]
  split_ifs
  exacts [agreeOn_inf_agreeOff.symm, by exfalso; linarith, rfl, rfl]

theorem lift_eq_path_of_steps (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : x.lift ϱ I = pathOfSteps I fun t => x.joinAt I (t - ϱ) := rfl

theorem div_nonpos_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem scale_path_of_steps {ξ : ℝ} (hξ : 0 < ξ) : (pathOfSteps I Y).rescaleTime ξ = pathOfSteps I fun t => Y (t / ξ) := by
  funext t
  simp only [rescaleTime, pathOfSteps, div_nonpos_iff_of_pos hξ]

theorem add_path_of_steps (h : ∀ t, (Y t).DependsOnlyOn I) (h' : ∀ t, (Y' t).DependsOnlyOn I') (hd : Disjoint I I') :
    (pathOfSteps I Y).add (pathOfSteps I' Y') = pathOfSteps (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, pathOfSteps]
  split_ifs
  exacts [sup_restrictions_of_disjoint (h t) (h' t) hd, rfl]

theorem move_path_of_steps {g : Equiv.Perm (Config N)} (h : (agreeOff I).move g = agreeOff I') :
    (pathOfSteps I Y).move g = pathOfSteps I' fun t => (Y t).move g := by
  funext t
  simp only [PartitionPath.move, pathOfSteps]
  split_ifs
  exacts [by rw [ConfigPartition.move_inf, h], rfl]

theorem AdmissibleStepFunction.move (h : AdmissibleStepFunction I Y) {g : Equiv.Perm (Config N)} (hg : (agreeOn I).move g = agreeOn I') :
    AdmissibleStepFunction I' fun t => (Y t).move g where
  toFiniteLeftStep := h.toFiniteLeftStep.map _
  mono := (monotone_move g).comp h.mono
  on t := hg.ge.trans (monotone_move g (h.on t))
  low := h.low.imp fun _ ht => (monotone_move g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, move_top]

theorem add_eq_path_of_steps_inf (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    x.add x' = pathOfSteps (I ∪ I') fun t => x.joinAt I t ⊓ x'.joinAt I' t := by
  rw [← add_path_of_steps (join_at_on x I) (join_at_on x' I') hd, path_of_steps_join_at h, path_of_steps_join_at h']

theorem adapted_inter (h : x.AdaptedTo I) (h' : x.AdaptedTo I') : x.AdaptedTo (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => on_inter (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have hAdaptedNeg : ∀ {J}, x.AdaptedTo J → StableUnderMixRows J (x t) := fun hAdm => hAdm.neg t ht ▸ stableUnderMixRows_inf_agree_off (join_at_on x _ t)
  exact ((hAdaptedNeg h).inter2 (hAdaptedNeg h')).eq_sup_agree_on_inf_agree_off
    (le_agree_off_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end AuxiliaryTheory.PartitionPathTheory
