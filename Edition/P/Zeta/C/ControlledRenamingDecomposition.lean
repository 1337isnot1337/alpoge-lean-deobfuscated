/- Reading edition
Represents renamings fixing a coordinate block as permutations of an auxiliary block
controlled by the fixed coordinates and proves stability under disjoint block swaps.
Plain field name `reindex2` is the renaming supported on the union of the two blocks.
Structure fields are not renamed.
-/

module
public import P.Zeta.C.ConditionalCoordinatePermutations

@[expose] public section

noncomputable section
namespace ZetaTheory.TransferCertificate.RenamingCommutators
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

structure ControlledRenaming (g : RenamingGroup) (I I' : Finset CoordSlot) : Prop where
  reindex2 : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : RenamingGroup} {I I' : Finset CoordSlot}

theorem ControlledRenaming.symm_keep (h : ControlledRenaming g I I') (ω : SampleDomain) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem ControlledRenaming.apply_of_not_mem_union (h : ControlledRenaming g I I') (ω : SampleDomain) {n : CoordSlot} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  agree_off_iff.1 (h.reindex2.1 ω) n hn

theorem ControlledRenaming.congr (h : ControlledRenaming g I I') {ω ω' : SampleDomain} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  agree_on_iff.1 (h.reindex2.2 ω ω' (agree_on_iff.2 hω))

theorem ControlledRenaming.symm_eq_on_union (h : ControlledRenaming g I I') {ω ω' : SampleDomain} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  agree_on_iff.1 (h.reindex2.inv2.2 ω ω' (agree_on_iff.2 hω))

def inducedBlockPerm (h : ControlledRenaming g I I') (ω : SampleDomain) : Equiv.Perm (BlockValues I') where
  toFun x := restrictTo I' (g.1 (replaceOn I' ω x))
  invFun x := restrictTo I' (g.1.symm (replaceOn I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', replaceOn I' ω (restrictTo I' (g.1 (replaceOn I' ω x))) n = g.1 (replaceOn I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [replace_block_of_mem _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [replace_block_of_not_mem _ _ h', h.keep _ n hI, replace_block_of_not_mem _ _ h']
    funext m
    have e' := h.symm_eq_on_union e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (replaceOn I' ω (restrictTo I' (g.1 (replaceOn I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, replace_block_of_mem _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', replaceOn I' ω (restrictTo I' (g.1.symm (replaceOn I' ω x))) n = g.1.symm (replaceOn I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [replace_block_of_mem _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [replace_block_of_not_mem _ _ h', h.symm_keep _ n hI, replace_block_of_not_mem _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (replaceOn I' ω (restrictTo I' (g.1.symm (replaceOn I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, replace_block_of_mem _ _ m.2]

theorem ControlledRenaming.restrict_eq_block_perm_apply (h : ControlledRenaming g I I') (ω : SampleDomain) : restrictTo I' (g.1 ω) = inducedBlockPerm h ω (restrictTo I' ω) := by
  show restrictTo I' (g.1 ω) = restrictTo I' (g.1 (replaceOn I' ω (restrictTo I' ω)))
  rw [replace_block_restrict]

theorem ControlledRenaming.induced_block_perm_eq_of_eq_on (h : ControlledRenaming g I I') {ω ω' : SampleDomain} (hω : ∀ n ∈ I, ω n = ω' n) : inducedBlockPerm h ω = inducedBlockPerm h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', replaceOn I' ω x n = replaceOn I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [replace_block_of_mem _ _ h', replace_block_of_mem _ _ h']
    · rw [replace_block_of_not_mem _ _ h', replace_block_of_not_mem _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem ControlledRenaming.apply_eq_replace_block (h : ControlledRenaming g I I') (ω : SampleDomain) : g.1 ω = replaceOn I' ω (inducedBlockPerm h ω (restrictTo I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [replace_block_of_mem _ _ h', ← h.restrict_eq_block_perm_apply]
    rfl
  · rw [replace_block_of_not_mem _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.apply_of_not_mem_union ω (by simp [hI, h'])

theorem exists_controlled_renaming_of_fix {Γ : Type} {T : SampleDomain → Γ} (hT : (SignedDigitExpansion.copySupport I).Is T) (hg : rename2 g T = T) :
    ∃ I' : Finset CoordSlot, Disjoint I I' ∧ ControlledRenaming g I I' := by
  obtain ⟨S, hS⟩ := (show IsLocalRenaming g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = agreeOn I := Locality.copySupport_is_iff_ker_eq_agreeOn.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (agreeOn I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact agree_on_iff.1 hf n hn

theorem ControlledRenaming.conj (hg : ControlledRenaming g I I') (hI : Disjoint I I') {e : RenamingGroup} {I₂ : Finset CoordSlot} (he : isInvolutiveSwap e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : ControlledRenaming (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, hTauImage, hfix⟩ := he
  have heR := (show isInvolutiveSwap e I' I₂ from ⟨τ, hτ, hinv, hTauImage, hfix⟩).renaming
  have hE : ∀ (ω : SampleDomain) (n : CoordSlot), e.1 ω n = ω (permuteIndex τ n) := fun ω n => by
    rw [hτ, ← Locality.permute_sample_symm_eq_of_involutive hinv, Locality.permute_sample_symm_apply]
  have hee : ∀ (ω : SampleDomain) (n : CoordSlot), e.1 ω (permuteIndex τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : RenamingGroup => f.1 ω n) heR.2
  have hoff : ∀ (ω : SampleDomain) (n : CoordSlot), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => agree_off_iff.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', permuteIndex τ n ∈ I₂ := fun n hn => hTauImage ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, permuteIndex τ n ∈ I' := fun n hn => by
    rw [← hTauImage] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : SampleDomain, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨renaming_of_coordinate_conditions (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have hNNotMemI : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : permuteIndex τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.apply_of_not_mem_union _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.apply_of_not_mem_union  _ (by simp [hNNotMemI, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end ZetaTheory.TransferCertificate.RenamingCommutators
