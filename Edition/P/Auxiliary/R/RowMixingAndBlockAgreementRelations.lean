/- Reading edition
Studies mixing two configurations along a finite block, relating agreement on and off the
block, intersections of blocks, an independence property for equivalence relations, and
how renamings act on these relations.
-/

module
public import P.Auxiliary.L.LocalRenamingPermutationGroups
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionEntropy
open PartitionPathRenaming
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : ConfigPartition N}

def mixRows (I : Finset N) (a b : Config N) : Config N := fun n => if n ∈ I then b n else a n

theorem agree_on_mix_rows (a b : Config N) : agreeOn I (mixRows I a b) b := agree_on_iff.2 fun _ hn => ite_eq_left hn
theorem agree_off_mix_rows (a b : Config N) : agreeOff I a (mixRows I a b) := agree_off_iff.2 fun _ hn => (ite_eq_right
    hn).symm

theorem mix_rows_eq_of_agree_off {a b : Config N} (h : agreeOff I a b) : mixRows I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [mixRows, hn, agree_off_iff.1 h n]

theorem mix_rows_congr_of_agree_on (c : Config N) {a b : Config N} (h : agreeOn I a b) : mixRows I c a = mixRows I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [mixRows, hn, agree_on_iff.1 h n]

theorem mix_rows_mix_rows_eq_inter (c a : Config N) : mixRows I' c (mixRows I c a) = mixRows (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [mixRows, h₁, h₂]

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I I') : agreeOff I ≤ agreeOn I' :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreeOn_inf_agreeOff : agreeOn I ⊓ agreeOff I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then agree_on_iff.1 e.1 n hn else agree_off_iff.1 e.2 n hn

theorem inf_agree_off_eq_bot_of_le (h : Y ≤ agreeOn I) : Y ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans agreeOn_inf_agreeOff.le)

theorem on_mono (h : Y.DependsOnlyOn I) (le : I ⊆ I') : Y.DependsOnlyOn I' := (agree_on_antitone le).trans h

theorem inf_on_union (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I') : (Y ⊓ Y').DependsOnlyOn (I ∪ I') :=
  le_inf (on_mono h Finset.subset_union_left) (on_mono h' Finset.subset_union_right)

theorem on_inter (h : Y.DependsOnlyOn I) (h' : Y.DependsOnlyOn I') : Y.DependsOnlyOn (I ∩ I') := fun a b e =>
  Y.trans (h' (agree_on_iff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [mixRows, hI, hn, agree_on_iff.1 e
      n]))
    (h (agree_on_mix_rows a b))

theorem inf_agree_off_sup_agree_on (h : Y.DependsOnlyOn I) : Y ⊓ agreeOff I ⊔ agreeOn I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ agreeOff I ⊔ agreeOn I).trans
    (le_sup_left (a := Y ⊓ agreeOff I) ⟨Y.trans e (Y.symm (h (agree_on_mix_rows a b))), agree_off_mix_rows a b⟩)
    (le_sup_right (b := agreeOn I) (agree_on_mix_rows a b))

theorem sup_restrictions_of_disjoint (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I') (hd : Disjoint I I') :
    Y ⊓ agreeOff I ⊔ Y' ⊓ agreeOff I' = Y ⊓ Y' ⊓ agreeOff (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((agree_off_le_agree_on_of_disjoint
      hd).trans h')))
    (inf_le_right.trans (agree_off_mono Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((agree_off_le_agree_on_of_disjoint hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (agree_off_mono Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨hY, eY'⟩, hOuterEq⟩ := e
  have hMixAgree : agreeOn I' (mixRows I a b) a := agree_on_iff.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : agreeOff I' (mixRows I a b) b :=
    agree_off_iff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [mixRows, hI, hn, agree_off_iff.1 hOuterEq n]
  exact (Y ⊓ agreeOff I ⊔ Y' ⊓ agreeOff I').trans
    (le_sup_left (a := Y ⊓ agreeOff I) ⟨Y.trans hY (Y.symm (h (agree_on_mix_rows a b))), agree_off_mix_rows a b⟩)
    (le_sup_right (b := Y' ⊓ agreeOff I') ⟨Y'.trans (h' hMixAgree) eY', hcb⟩)

def StableUnderMixRows (I : Finset N) (Z : ConfigPartition N) : Prop := ∀ c a b, Z a b → Z (mixRows I c a) (mixRows I c b)

theorem independent_inf_agree_off (h : Y.DependsOnlyOn I) : StableUnderMixRows I (Y ⊓ agreeOff I) := fun c a b e =>
  ⟨Y.trans (h (agree_on_mix_rows c a)) (Y.trans e.1 (Y.symm (h (agree_on_mix_rows c b)))),
    agree_off_iff.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem StableUnderMixRows.inter2 (h : StableUnderMixRows I Z) (h' : StableUnderMixRows I' Z) : StableUnderMixRows (I ∩ I') Z := fun c a b e => by
  rw [← mix_rows_mix_rows_eq_inter, ← mix_rows_mix_rows_eq_inter]
  exact h' c _ _ (h c a b e)

theorem StableUnderMixRows.eq_sup_agree_on_inf_agree_off (h : StableUnderMixRows I Z) (le : Z ≤ agreeOff I) : Z = (Z ⊔ agreeOn I) ⊓ agreeOff I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := agreeOn I) (c := Setoid.comap (mixRows I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (mixRows I a x) (mixRows I a y); rw [mix_rows_congr_of_agree_on a e']) e.1
  change Z (mixRows I a a) (mixRows I a b) at this
  rwa [mix_rows_eq_of_agree_off ((agreeOff I).refl' a), mix_rows_eq_of_agree_off e.2] at this

theorem le_agree_off_inter (h : Z ≤ agreeOff I) (h' : Z ≤ agreeOff I') : Z ≤ agreeOff (I ∩ I') := fun _ _ e =>
  agree_off_iff.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [agree_off_iff.1 (h e) n hn, agree_off_iff.1 (h' e) n hn]

theorem move_bot (g : Equiv.Perm (Config N)) : (⊥ : ConfigPartition N).move g = ⊥ := (moveOrderIso g).map_bot
theorem move_top (g : Equiv.Perm (Config N)) : (⊤ : ConfigPartition N).move g = ⊤ := (moveOrderIso g).map_top

private theorem agree_off_map_of_renaming_disjoint {g : Equiv.Perm (Config N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : Config N} (e : agreeOff I' x y) : agreeOff I' (g x) (g y) := agree_off_iff.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact agree_on_iff.1 (hg.2 x y (agree_on_iff.2 fun m hm => agree_off_iff.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [agree_off_iff.1 (hg.1 x) n hI, agree_off_iff.1 (hg.1 y) n hI]
    exact agree_off_iff.1 e n hn

theorem move_agree_off_of_disjoint {g : Equiv.Perm (Config N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (agreeOff I').move g = agreeOff I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using agree_off_map_of_renaming_disjoint hg hd e,
    fun e => agree_off_map_of_renaming_disjoint hg.inv2 hd e⟩

theorem renaming_conj_of_move_agreement {g r : Equiv.Perm (Config N)} (hg : Renaming g I) (h₁ : (agreeOn I).move r = agreeOn
    I')
    (h₂ : (agreeOff I).move r = agreeOff I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change agreeOff I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change agreeOn I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end AuxiliaryTheory.PartitionEntropy
