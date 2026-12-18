/- Reading edition
Builds a group homomorphism that lets a permutation act only on the zeroth copy of each
index, proves its composition and inverse laws, and identifies it with a suitable
conjugation. Names that state false mathematics and cannot be renamed in this module
alone: `AvoidsZeroDirection` says a finset avoids the image of the zeroth-copy
embedding, with no zero direction, and `copyIndex` also names the embedding
homomorphism itself, not a copy index.
-/

module
public import P.Auxiliary.L.LocalRenamingPermutationGroups

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory

def copyZeroAct (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) : Config CoordSlot := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (CoordSlot.upper_companion 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem config_val_congr2 (ω : Config CoordSlot) {n n' : CoordSlot} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem unpair_copyIndex_zero (m : CoordSlot) : Nat.unpair (CoordSlot.copyIndex 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem copyIndex_zero_unpair {n : CoordSlot} (h : (Nat.unpair n.2).1 = 0) : CoordSlot.copyIndex 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem upperCompanion_copyZeroAct (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) : CoordSlot.upper_companion 0 (copyZeroAct g ω) = g (CoordSlot.upper_companion 0 ω) := by
  funext m
  apply Fin.ext
  show ((copyZeroAct g ω (CoordSlot.copyIndex 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (CoordSlot.copyIndex 0 m).2).1 = 0 := by rw [unpair_copyIndex_zero]
  unfold copyZeroAct
  rw [if_pos h0]
  exact config_val_congr2 _ (by rw [unpair_copyIndex_zero]; rfl)

theorem copyZeroAct_of_ne (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) {n : CoordSlot} (h : (Nat.unpair n.2).1 ≠ 0) :
    copyZeroAct g ω n = ω n := by
  unfold copyZeroAct
  rw [if_neg h]

theorem copyZeroAct_of_eq (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) {n : CoordSlot} (h : (Nat.unpair n.2).1 = 0) :
    (copyZeroAct g ω n : ℕ) = (g (CoordSlot.upper_companion 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((CoordSlot.upper_companion 0 (copyZeroAct g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (CoordSlot.upper_companion 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [upperCompanion_copyZeroAct]
  rw [← this]
  exact config_val_congr2 _ (copyIndex_zero_unpair h).symm

theorem copyZeroAct_of_fixed (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) (hg : g (CoordSlot.upper_companion 0 ω) = CoordSlot.upper_companion 0 ω) :
    copyZeroAct g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [copyZeroAct_of_eq g ω h, hg]
    exact config_val_congr2 _ (copyIndex_zero_unpair h)
  · exact copyZeroAct_of_ne g ω h

theorem copyZeroAct_comp (g g' : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) :
    copyZeroAct g (copyZeroAct g' ω) = copyZeroAct (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [copyZeroAct_of_eq _ _ h, copyZeroAct_of_eq _ _ h, upperCompanion_copyZeroAct]
    rfl
  · rw [copyZeroAct_of_ne _ _ h, copyZeroAct_of_ne _ _ h, copyZeroAct_of_ne _ _ h]

theorem agree_off_iff {J : Finset CoordSlot} {a b : Config CoordSlot} : (agreeOff J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : Config CoordSlot) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : Config CoordSlot) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem agree_on_iff {J : Finset CoordSlot} {a b : Config CoordSlot} : (agreeOn J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : Config CoordSlot) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : Config CoordSlot) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem copyZeroAct_inv_left (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) : copyZeroAct g⁻¹ (copyZeroAct g ω) = ω := by
  rw [copyZeroAct_comp]
  apply copyZeroAct_of_fixed
  rw [inv_mul_cancel]
  rfl

theorem copyZeroAct_inv_right (g : Equiv.Perm (Config CoordSlot)) (ω : Config CoordSlot) : copyZeroAct g (copyZeroAct g⁻¹ ω) = ω := by
  rw [copyZeroAct_comp]
  apply copyZeroAct_of_fixed
  rw [mul_inv_cancel]
  rfl

def inducedConfigPerm (g : Equiv.Perm (Config CoordSlot)) : Equiv.Perm (Config CoordSlot) :=
  ⟨copyZeroAct g, copyZeroAct g⁻¹, copyZeroAct_inv_left g, copyZeroAct_inv_right g⟩

theorem embeddingPermutation_one : inducedConfigPerm 1 = 1 := by
  ext ω n
  exact congrArg (fun x : Config CoordSlot => (x n : ℕ)) (copyZeroAct_of_fixed 1 ω rfl)

theorem embeddingPermutation_mul (g g' : Equiv.Perm (Config CoordSlot)) : inducedConfigPerm (g * g') = inducedConfigPerm g * inducedConfigPerm g' := by
  ext ω n
  show (copyZeroAct (g * g') ω n : ℕ) = (copyZeroAct g (copyZeroAct g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [copyZeroAct_of_eq _ _ h, copyZeroAct_of_eq _ _ h, upperCompanion_copyZeroAct]
    rfl
  · rw [copyZeroAct_of_ne _ _ h, copyZeroAct_of_ne _ _ h, copyZeroAct_of_ne _ _ h]

theorem renaming_embeddingPermutation {g : Equiv.Perm (Config CoordSlot)} {I : Finset CoordSlot} (hg : Renaming g I) :
    Renaming (inducedConfigPerm g) (I.image (CoordSlot.copyIndex 0)) := by
  refine ⟨fun ω => agree_off_iff.2 fun n hn => ?_, fun ω ω' hω => agree_on_iff.2 fun n hn => ?_⟩
  · show copyZeroAct g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, copyIndex_zero_unpair h⟩)
      apply Fin.ext
      rw [copyZeroAct_of_eq g ω h, agree_off_iff.1 (hg.1 (CoordSlot.upper_companion 0 ω)) _ hm]
      exact config_val_congr2 _ (copyIndex_zero_unpair h)
    · exact copyZeroAct_of_ne g ω h
  · show copyZeroAct g ω n = copyZeroAct g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (CoordSlot.copyIndex 0 m).2).1 = 0 := by rw [unpair_copyIndex_zero]
    have hres : (agreeOn I) (CoordSlot.upper_companion 0 ω) (CoordSlot.upper_companion 0 ω') :=
      agree_on_iff.2 fun m' hm' => agree_on_iff.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := agree_on_iff.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [copyZeroAct_of_eq g ω h0, copyZeroAct_of_eq g ω' h0]
    have hmm : ((CoordSlot.copyIndex 0 m).1, (Nat.unpair (CoordSlot.copyIndex 0 m).2).2) = m := by rw [unpair_copyIndex_zero]; rfl
    rw [config_val_congr2 _ hmm, config_val_congr2 _ hmm, hgm m hm]

theorem isLocalRenaming_embeddingPermutation (g : finiteRenamingGroup CoordSlot) : IsLocalRenaming (inducedConfigPerm g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, renaming_embeddingPermutation hI⟩

def copyIndex : finiteRenamingGroup CoordSlot →* finiteRenamingGroup CoordSlot where
  toFun g := ⟨inducedConfigPerm g.1, isLocalRenaming_embeddingPermutation g⟩
  map_one' := Subtype.ext embeddingPermutation_one
  map_mul' g g' := Subtype.ext (embeddingPermutation_mul g.1 g'.1)

theorem copyHom_apply_copy (g : finiteRenamingGroup CoordSlot) (ω : Config CoordSlot) (m : CoordSlot) :
    ((copyIndex g).1 ω (CoordSlot.copyIndex 0 m) : ℕ) = (g.1 (CoordSlot.upper_companion 0 ω) m : ℕ) := by
  have := congrArg (fun x : Config CoordSlot => (x m : ℕ)) (upperCompanion_copyZeroAct g.1 ω)
  exact this

theorem copyHom_apply_of_not_copy (g : finiteRenamingGroup CoordSlot) (ω : Config CoordSlot) {n : CoordSlot} (hn : ∀ m, CoordSlot.copyIndex 0 m ≠ n) :
    (copyIndex g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (copyIndex_zero_unpair h)
  exact copyZeroAct_of_ne g.1 ω h

theorem conj_eq_copyHom {I : Finset CoordSlot} {g : finiteRenamingGroup CoordSlot} (hg : Renaming g.1 I) (σ : Equiv.Perm CoordSlot) (s : finiteRenamingGroup CoordSlot)
    (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) :
    s * g * s⁻¹ = copyIndex g := by
  have hsi : ∀ (ω : Config CoordSlot) (n : CoordSlot), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (copyZeroAct g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : CoordSlot.copyIndex 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, unpair_copyIndex_zero]
    have hAgreeOnUpperCompanion : (agreeOn I) (s.1⁻¹ ω) (CoordSlot.upper_companion 0 ω) := agree_on_iff.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := agree_on_iff.1 (hg.2 _ _ hAgreeOnUpperCompanion) _ hI
    rw [hg', copyZeroAct_of_eq g.1 ω h0]
    exact config_val_congr2 _ (CoordSlot.copyIndex_inj (hn.trans (copyIndex_zero_unpair h0).symm)).2
  ·
    rw [agree_off_iff.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, copyIndex_zero_unpair h0])
        rw [this]; exact hm
      rw [copyZeroAct_of_eq g.1 ω h0, agree_off_iff.1 (hg.1 (CoordSlot.upper_companion 0 ω)) _ hm]
      exact config_val_congr2 _ (copyIndex_zero_unpair h0).symm
    · rw [copyZeroAct_of_ne g.1 ω h0]

def AvoidsZeroDirection (I : Finset CoordSlot) : Prop := ∀ n ∈ I, ∀ m, CoordSlot.copyIndex 0 m ≠ n

end ZetaTheory.ScalarExtensionEquiv
