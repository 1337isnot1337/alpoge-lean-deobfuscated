/- Reading edition
Defines affinely compatible permutations and local copies of partition paths, proves
composition and inversion rules, and combines disjoint local moves into single renamings
agreeing with each move.
-/

module
public import P.Analytic.S.SingleModuleReexportH

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SigmaProd

structure AffineCompatible (g : Equiv.Perm (Config CoordSlot)) (I B : Finset CoordSlot) : Prop where
  exists_uniform_gram_eq : (agreeOn I).move g = agreeOn B
  hMove4 : (agreeOff I).move g = agreeOff B

private theorem agreeOn_iff {I : Finset CoordSlot} {ω ω' : Config CoordSlot} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem agreeOff_iff {I : Finset CoordSlot} {ω ω' : Config CoordSlot} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace AffineCompatible
variable {g g' : Equiv.Perm (Config CoordSlot)} {I B B' : Finset CoordSlot}

theorem mul (h' : AffineCompatible g' B B') (h : AffineCompatible g I B) : AffineCompatible (g' * g) I B' :=
  ⟨by rw [ConfigPartition.move_mul, h.exists_uniform_gram_eq, h'.exists_uniform_gram_eq], by rw [ConfigPartition.move_mul, h.hMove4, h'.hMove4]⟩

theorem inv2 (h : AffineCompatible g I B) : AffineCompatible g⁻¹ B I :=
  ⟨by rw [← h.exists_uniform_gram_eq, ← ConfigPartition.move_mul, inv_mul_cancel, ConfigPartition.move_one],
    by rw [← h.hMove4, ← ConfigPartition.move_mul, inv_mul_cancel, ConfigPartition.move_one]⟩

theorem adapted2 (h : AffineCompatible g I B) {x : PartitionPath CoordSlot} (hx : x.AdaptedTo I) : (x.move g).AdaptedTo B :=
  hx.move h.exists_uniform_gram_eq h.hMove4

theorem agreeOn_iff_of_compatible (h : AffineCompatible g I B) {ω ω' : Config CoordSlot} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← agreeOn_iff, ← agreeOn_iff, ← h.exists_uniform_gram_eq]
  show agreeOn I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end AffineCompatible

private theorem move_eq_of_agreeOn_symm {B : Finset CoordSlot} {g g' : Equiv.Perm (Config CoordSlot)}
    (h₁ : ∀ ω, agreeOn B (g.symm ω) (g'.symm ω)) (h₂ : (agreeOff B).move g = (agreeOff B).move g')
    {x : PartitionPath CoordSlot} (hx : x.AdaptedTo B) : x.move g = x.move g' := by
  have key : ∀ Y : ConfigPartition CoordSlot, agreeOn B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show ConfigPartition.move g (x t) = ConfigPartition.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, ConfigPartition.move_inf, ConfigPartition.move_inf, h₂, key (x.joinAt B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (Config CoordSlot)} {B B' : Finset CoordSlot}

private def swapConfig (u : Equiv.Perm (Config CoordSlot)) (B B' : Finset CoordSlot) (ω : Config CoordSlot) : Config CoordSlot :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem swap_with_image_apply_target {n : CoordSlot} (hn : n ∈ B') (ω : Config CoordSlot) :
    swapConfig u B B' ω n = u ω n := by simp [swapConfig, hn]

private theorem swap_with_image_apply_source (hd : Disjoint B B') {n : CoordSlot} (hn : n ∈ B) (ω : Config CoordSlot) :
    swapConfig u B B' ω n = u⁻¹ ω n := by simp [swapConfig, hn, Finset.disjoint_left.1 hd hn]

private theorem swap_with_image_apply_outside {n : CoordSlot} (hn : n ∉ B) (hn' : n ∉ B') (ω : Config CoordSlot) :
    swapConfig u B B' ω n = ω n := by simp [swapConfig, hn, hn']

private theorem swapConfig_involutive (hu : AffineCompatible u B B') (hd : Disjoint B B') :
    Function.Involutive (swapConfig u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [swap_with_image_apply_target h', hu.agreeOn_iff_of_compatible.2 (fun m hm => swap_with_image_apply_source hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [swap_with_image_apply_source hd h, hu.inv2.agreeOn_iff_of_compatible.2 (fun m hm => swap_with_image_apply_target hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [swap_with_image_apply_outside h h', swap_with_image_apply_outside h h']

theorem AffineCompatible.exists_renaming_of_perm (hu : AffineCompatible u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : PartitionPath CoordSlot, x.AdaptedTo B → x.move h = x.move u := by
  have hi := swapConfig_involutive hu hd
  refine ⟨⟨swapConfig u B B', swapConfig u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => move_eq_of_agreeOn_symm (fun ω => ?_) ?_ hx⟩
  · show agreeOff (B ∪ B') (swapConfig u B B' ω) ω
    refine agreeOff_iff.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact swap_with_image_apply_outside hn.1 hn.2 ω
  · show agreeOn (B ∪ B') (swapConfig u B B' ω) (swapConfig u B B' ω')
    have hAgree := agreeOn_iff.1 hω
    refine agreeOn_iff.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [swap_with_image_apply_source hd hn, swap_with_image_apply_source hd hn]
      exact hu.inv2.agreeOn_iff_of_compatible.2 (fun m hm => hAgree m (Finset.mem_union_right _ hm)) n hn
    · rw [swap_with_image_apply_target hn, swap_with_image_apply_target hn]
      exact hu.agreeOn_iff_of_compatible.2 (fun m hm => hAgree m (Finset.mem_union_left _ hm)) n hn
  · exact agreeOn_iff.2 fun n hn => swap_with_image_apply_source hd hn ω
  · rw [hu.hMove4]
    ext a b
    show agreeOff B (swapConfig u B B' a) (swapConfig u B B' b) ↔ agreeOff B' a b
    rw [agreeOff_iff, agreeOff_iff]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.agreeOn_iff_of_compatible.1 (fun m hm => ?_) n hB
        rw [← swap_with_image_apply_target hm, ← swap_with_image_apply_target hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [swap_with_image_apply_outside hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [swap_with_image_apply_target hB', swap_with_image_apply_target hB']
        exact hu.agreeOn_iff_of_compatible.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [swap_with_image_apply_outside hn hB', swap_with_image_apply_outside hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (Config CoordSlot)} {B B' : A → Finset CoordSlot}

private theorem exists_renaming_of_disjoint_moves (hu : ∀ a ∈ s, AffineCompatible (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.AdaptedTo (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one2 _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).exists_renaming_of_perm
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [PartitionPath.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).adapted2 hx).move_eq_of_disjoint_support hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.move_eq_of_disjoint_support hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem exists_simultaneous_local_renaming (hu : ∀ a ∈ s, AffineCompatible (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsLocalRenaming h ∧ ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.AdaptedTo (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, hDisj, hfix⟩ := AuxiliaryTheory.exists_renaming (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, hWProp⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, AffineCompatible w (B a) ((B a).image σ) := fun a => ⟨(hWProp _).1, (hWProp _).2⟩
  have hImageDisj : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (hDisj.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := exists_renaming_of_disjoint_moves (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).inv2)
    (fun a ha => hImageDisj a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, hImageDisj a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(hImageDisj b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, IsLocalRenaming.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [PartitionPath.move_mul, hm₂ a ha _ ((hwc a).adapted2 hx), ← PartitionPath.move_mul, inv_mul_cancel_right]

def IsLocalCopy (φ : PartitionPath CoordSlot → PartitionPath CoordSlot) (I B : Finset CoordSlot) : Prop :=
  ∃ g, IsLocalRenaming g ∧ AffineCompatible g I B ∧ ∀ x : PartitionPath CoordSlot, x.AdaptedTo I → φ x = x.move g

namespace IsLocalCopy
variable {φ φ' : PartitionPath CoordSlot → PartitionPath CoordSlot} {I B B' : Finset CoordSlot} {x : PartitionPath CoordSlot}

theorem adapted2 (h : IsLocalCopy φ I B) (hx : x.AdaptedTo I) : (φ x).AdaptedTo B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.adapted2 hx

theorem norm (h : IsLocalCopy φ I B) (hx : x.AdaptedTo I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ PartitionPath.IsFinitelyAdapted.norm_move ⟨I, hx⟩ hg

theorem comp (h' : IsLocalCopy φ' B B') (h : IsLocalCopy φ I B) : IsLocalCopy (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.adapted2 hx), PartitionPath.move_mul]
end IsLocalCopy

theorem copy_filtration (c : ℕ) (I : Finset CoordSlot) : IsLocalCopy (PartitionPath.copyFiltration c) I (I.image (CoordSlot.copyIndex c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_renaming_realizing_copy c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem disjoint_copy_move {m : ℕ} (c : DisjointCopySystem m) (j : Fin m) (k : Fin (c.q j)) :
    IsLocalCopy (PartitionPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.exists_uniform_gram_eq j k, c.hMove4 j k⟩, fun _ _ => rfl⟩

theorem exists_renaming_between_copy_families {I : A → Finset CoordSlot} {φ φ' : A → PartitionPath CoordSlot → PartitionPath CoordSlot}
    (h : ∀ a ∈ s, IsLocalCopy (φ a) (I a) (B a)) (h' : ∀ a ∈ s, IsLocalCopy (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsLocalRenaming g ∧ ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.AdaptedTo (I a) → (φ a x).move g = φ' a x := by
  simp only [IsLocalCopy] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, hRatio⟩ := exists_simultaneous_local_renaming (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.inv2) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, hRatio a ha _ ((hg a ha).2.1.adapted2 hx), ← PartitionPath.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end AuxiliaryTheory.SigmaProd
