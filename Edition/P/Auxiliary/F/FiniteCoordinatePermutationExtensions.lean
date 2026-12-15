/- Reading edition
Extends injections into disjoint copies to label-preserving involutions, transports
configuration agreement through coordinate permutations, and extends finite injections
preserving first coordinates.
-/

module

public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ConfigRenaming
open PartitionPathRenaming
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def swapWithImage (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem swap_with_image_of_mem {n : α} (hn : n ∈ J) : swapWithImage J f n = f n := ite_eq_left hn

theorem swap_with_image_of_not_mem_union {n : α} (hn : n ∉ J ∪ J.image f) : swapWithImage J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [swapWithImage, ite_eq_right hn.1, ite_eq_right hn.2]

theorem swap_with_image_apply_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    swapWithImage J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [swapWithImage, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem swap_with_image_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (swapWithImage J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [swap_with_image_of_mem hn, swap_with_image_apply_image hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [swap_with_image_apply_image hf hd hm, swap_with_image_of_mem hm]
  · rw [swap_with_image_of_not_mem_union hn, swap_with_image_of_not_mem_union hn]

theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(swap_with_image_involutive hf hd).toPerm, fun n => ?_, Equiv.ext (swap_with_image_involutive hf hd),
    fun n hn => swap_with_image_of_mem hn, fun n hn => swap_with_image_of_not_mem_union hn⟩
  change label (swapWithImage J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [swap_with_image_of_mem hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [swap_with_image_apply_image hf hd hm, hl m hm]
  · rw [swap_with_image_of_not_mem_union hn]

end Swap

section GroupAction2
variable {N : Type} [SizedIndex N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n) (n : N) :
    SizedIndex.size (σ.symm n) = SizedIndex.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem config_val_congr (ω : Config N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def permuteCoords (σ : Equiv.Perm N) (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n) : Equiv.Perm (Config N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (config_val_congr ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (config_val_congr ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n)

theorem permute_coords_apply_val (ω : Config N) (n : N) : (permuteCoords σ hσ ω (σ n) : ℕ) = ω n :=
  config_val_congr ω (σ.symm_apply_apply n)

theorem permute_coords_symm_eq_iff {a b : Config N} {n : N} :
    (permuteCoords σ hσ).symm a n = (permuteCoords σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem renaming_permute_coords {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (permuteCoords σ hσ) S := by
  refine ⟨fun ω => agree_off_iff.2 fun n hn => Fin.ext ?_, fun ω ω' e => agree_on_iff.2 fun n hn => ?_⟩
  · exact config_val_congr ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (size_symm_eq hσ n)) (agree_on_iff.1 e _ mem)

theorem move_agree_on_permute_coords (I : Finset N) : (agreeOn I).move (permuteCoords σ hσ) = agreeOn (I.image σ) := by
  ext a b
  simp only [move_iff, agree_on_iff, permute_coords_symm_eq_iff, Finset.forall_mem_image]

theorem move_agree_off_permute_coords (I : Finset N) : (agreeOff I).move (permuteCoords σ hσ) = agreeOff (I.image σ) := by
  ext a b
  simp only [move_iff, agree_off_iff, permute_coords_symm_eq_iff]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end GroupAction2

instance : Nonempty CoordSlot := ⟨(0, 0)⟩

theorem exists_disjoint_copy_involution (J A : Finset CoordSlot) : ∃ σ : Equiv.Perm CoordSlot, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : CoordSlot → CoordSlot := fun n => (n.1, n.2 + B)
  have remove_basic_tensor : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : CoordSlot => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, pairing_involutive, hPermOnImage, fix⟩ := exists_label_preserving_involution (fun n : CoordSlot => n.1) inj
    (remove_basic_tensor.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr hPermOnImage
  exact ⟨σ, keep, pairing_involutive, image ▸ remove_basic_tensor, image ▸ fix⟩

theorem exists_finite_perm_extending_inj (I : Finset CoordSlot) (f : CoordSlot → CoordSlot) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm CoordSlot) (S : Finset CoordSlot), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, pairing_involutive, remove_basic_tensor, fix⟩ := exists_disjoint_copy_involution I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm CoordSlot => e n) pairing_involutive
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset CoordSlot) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, hFormPreserved, -, hPermOnImage, fix'⟩ := exists_label_preserving_involution (fun n : CoordSlot => n.1) inj
    (image ▸ (remove_basic_tensor.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (hFormPreserved _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, hPermOnImage _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end AuxiliaryTheory.ConfigRenaming
