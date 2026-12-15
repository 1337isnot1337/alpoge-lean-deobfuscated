/- Reading edition
Constructs involutive swaps exchanging a finite set with its disjoint image, extends
label-preserving injections to permutations of pair indices, and shows coordinate
permutations transport agreement relations to image sets.
-/

module
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ConfigRenaming
open PartitionPathRenaming
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def swapWithImage (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem swap_with_image_of_mem {n : α} (hn : n ∈ J) : swapWithImage J f n = f n := by
  simp only [swapWithImage, hn, ↓reduceIte]

theorem swap_with_image_of_not_mem_union {n : α} (hn : n ∉ J ∪ J.image f) : swapWithImage J f n = n := by
  simp_all [swapWithImage]

theorem swap_with_image_apply_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    swapWithImage J f (f n) = n := by
  have hIndexEq10 := Finset.mem_image_of_mem f hn
  simp only [swapWithImage, Finset.disjoint_left.1 hd hIndexEq10, hIndexEq10, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem swap_with_image_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (swapWithImage J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [swap_with_image_of_mem h₁, swap_with_image_apply_image hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [swap_with_image_apply_image hf hd hm, swap_with_image_of_mem hm]
  simp [swap_with_image_of_not_mem_union, h₁, h₂]

theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := swap_with_image_involutive hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => swap_with_image_of_mem hn,
    fun n hn => swap_with_image_of_not_mem_union hn⟩
  show label (swapWithImage J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [swap_with_image_of_mem h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [swap_with_image_apply_image hf hd hm, hl m hm]
  simp [swap_with_image_of_not_mem_union, h₁, h₂]

end Swap

section GroupAction2
variable {N : Type} [SizedIndex N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n) (n : N) :
    SizedIndex.size (σ.symm n) = SizedIndex.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg SizedIndex.size (σ.apply_symm_apply n))

theorem config_val_congr (ω : Config N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def permuteCoords (σ : Equiv.Perm N) (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n) : Equiv.Perm (Config N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (config_val_congr ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (config_val_congr ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n)

theorem permute_coords_apply_val (ω : Config N) (n : N) : (permuteCoords σ hσ ω (σ n) : ℕ) = ω n :=
  config_val_congr ω (σ.symm_apply_apply n)

theorem permute_coords_symm_eq_iff {a b : Config N} {n : N} :
    (permuteCoords σ hσ).symm a n = (permuteCoords σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem renaming_permute_coords {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (permuteCoords σ hσ) S := by
  refine ⟨fun ω => agree_off_iff.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    config_val_congr ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => agree_on_iff.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [agree_on_iff.1 e _ hm])

theorem move_agree_on_permute_coords (I : Finset N) : (agreeOn I).move (permuteCoords σ hσ) = agreeOn (I.image σ) := by
  ext a b
  rw [move_iff, agree_on_iff, agree_on_iff, Finset.forall_mem_image]
  simp only [permute_coords_symm_eq_iff hσ]

theorem move_agree_off_permute_coords (I : Finset N) : (agreeOff I).move (permuteCoords σ hσ) = agreeOff (I.image σ) := by
  ext a b
  rw [move_iff, agree_off_iff, agree_off_iff]
  simp only [permute_coords_symm_eq_iff hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end GroupAction2

instance : Nonempty CoordSlot := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem exists_renaming (J A : Finset CoordSlot) : ∃ σ : Equiv.Perm CoordSlot, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : CoordSlot => (n : ℕ × ℕ).2) hy⟩
  let f : CoordSlot → CoordSlot := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz hZMemUnion => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ hZMemUnion
  obtain ⟨σ, hl, hSigmaInvolutive, hSigmaEqOnJ, hout⟩ := exists_label_preserving_involution (fun n : CoordSlot => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have hImageSigmaEq : J.image σ = J.image f := Finset.image_congr fun n hn => hSigmaEqOnJ n hn
  exact ⟨σ, hl, hSigmaInvolutive, hImageSigmaEq ▸ hd, hImageSigmaEq ▸ hout⟩

theorem exists_finite_perm_extending_inj (I : Finset CoordSlot) (f : CoordSlot → CoordSlot) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm CoordSlot) (S : Finset CoordSlot), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, hTauCoord, hTauInvolutive, hTauImageDisjoint, hTauOutside⟩ := exists_renaming I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun hTauInvolutive
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have hIndexEq10 : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := hIndexEq10 ▸ (hTauImageDisjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, hTauCoord] using hl
  obtain ⟨ρ, hRhoPreservesLabel, -, hRhoEqOnDomain, hRhoOutside⟩ := exists_label_preserving_involution (fun n : CoordSlot => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (hRhoPreservesLabel (τ n)).trans (hTauCoord n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [hRhoEqOnDomain _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, hTauOutside n (by simp [hn]), hRhoOutside n (by simp [hIndexEq10, hn])]

end AuxiliaryTheory.ConfigRenaming
