/- Reading edition
Constructs a size-preserving involution exchanging a finite set of pair indices with a
fresh indexed copy and fixing every index outside their union.
-/

module

public import P.Zeta.S.ShiftedHeightTransferSiteConstruction

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CopySwap

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

open Classical in
def swapWithImage (D : Finset CoordSlot) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem pair_not_mem_of_snd_lt {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem swap_with_image_of_mem {D : Finset CoordSlot} {c k m : ℕ} (h : (k, m) ∈ D) : swapWithImage D c k m = Nat.pair c m := by
  simp [swapWithImage, h]

theorem swap_with_image_pair_of_mem {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    swapWithImage D c k (Nat.pair c m) = m := by
  simp [swapWithImage, pair_not_mem_of_snd_lt hc k m, h]

theorem swap_with_image_eq_self {D : Finset CoordSlot} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : swapWithImage D c k m = m := by
  unfold swapWithImage
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem swap_with_image_involutive2 {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (swapWithImage D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [swap_with_image_of_mem hm, swap_with_image_pair_of_mem hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', swap_with_image_pair_of_mem hc h2.2, swap_with_image_of_mem h2.2]
    · rw [swap_with_image_eq_self hm h2, swap_with_image_eq_self hm h2]

def copySwapPerm {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (swap_with_image_involutive2 hc k)

theorem permuteIndex_copySwap_twice {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : CoordSlot) :
    permuteIndex (copySwapPerm hc) (permuteIndex (copySwapPerm hc) n) = n := by
  simp only [permuteIndex, copySwapPerm, Function.Involutive.coe_toPerm]
  rw [swap_with_image_involutive2 hc n.1 n.2]
  rfl

theorem permuteIndex_copySwap_of_mem {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : CoordSlot} (hn : n ∈ D) :
    permuteIndex (copySwapPerm hc) n = CoordSlot.copyIndex c n := by
  simp only [permuteIndex, copySwapPerm, Function.Involutive.coe_toPerm, CoordSlot.copyIndex]
  rw [swap_with_image_of_mem (show (n.1, n.2) ∈ D from hn)]

theorem image_copySwap_eq_image_copyIndex {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (permuteIndex (copySwapPerm hc)) = D.image (CoordSlot.copyIndex c) :=
  Finset.image_congr fun _ hn => permuteIndex_copySwap_of_mem hc hn

theorem permuteIndex_copySwap_eq_self {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : CoordSlot} (hn : n ∉ D)
    (hn' : n ∉ D.image (CoordSlot.copyIndex c)) : permuteIndex (copySwapPerm hc) n = n := by
  simp only [permuteIndex, copySwapPerm, Function.Involutive.coe_toPerm]
  rw [swap_with_image_eq_self (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [CoordSlot.copyIndex]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem size_permuteIndex_copySwap {D : Finset CoordSlot} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : CoordSlot) :
    SizedIndex.size (permuteIndex (copySwapPerm hc) n) = SizedIndex.size n := rfl

theorem exists_involutive_copy_swap (D : Finset CoordSlot) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : finiteRenamingGroup CoordSlot, isInvolutiveSwap σ D (D.image (CoordSlot.copyIndex c)) := by
  let e : Equiv.Perm CoordSlot := Function.Involutive.toPerm _ (permuteIndex_copySwap_twice hc)
  obtain ⟨g, hGSpec, hg, -⟩ := exists_renaming_of_index_perm e (fun n => size_permuteIndex_copySwap hc n)
    (D ∪ D.image (CoordSlot.copyIndex c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact permuteIndex_copySwap_eq_self hc hn.1 hn.2)
  have hGEq : g = permuteSample (copySwapPerm hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := permuteIndex_copySwap_twice hc n
    rw [hee] at key
    rw [key]
    simp only [permuteSample, Equiv.coe_fn_mk, copySwapPerm]
    rfl
  refine ⟨⟨g, ⟨_, hGSpec⟩⟩, copySwapPerm hc, hGEq, permuteIndex_copySwap_twice hc, image_copySwap_eq_image_copyIndex hc, ?_⟩
  intro n hn hn'
  exact permuteIndex_copySwap_eq_self hc hn hn'

end ZetaTheory.ScalarExtensionEquiv.CopySwap
