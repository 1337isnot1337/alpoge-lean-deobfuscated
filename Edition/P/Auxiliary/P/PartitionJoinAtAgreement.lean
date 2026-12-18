/- Reading edition
Uses row mixing and agreement setoids on index sets to decompose relations, then computes
the join at an index set for lifted, shifted, constant, renamed and summed partition
paths.
-/

module
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles
open PartitionPathRenaming PartitionPath
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' D : Finset N} {x x' : PartitionPath N} {Y Y' Z : ConfigPartition N}

private def splice (I : Finset N) (a b : Config N) : Config N := fun n => if n ∈ I then b n else a n
private theorem agreeOn_splice (a b : Config N) : agreeOn I (splice I a b) b := agree_on_iff.2 fun n hn => by simp [splice, hn]
private theorem agreeOff_splice (a b : Config N) : agreeOff I a (splice I a b) := agree_off_iff.2 fun n hn => by simp [splice, hn]
private theorem rel_of_agree_on (h : Y.DependsOnlyOn I) {a b : Config N} (e : agreeOn I a b) : Y a b := h e
private theorem sup_rel_of_rel_of_rel {r s : ConfigPartition N} {a c b : Config N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I D) : agreeOff I ≤ agreeOn D :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreeOn_inf_agreeOff : agreeOn I ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [agree_on_iff.1 e.1 n hn, agree_off_iff.1 e.2 n hn]

theorem inf_agree_off_sup_agree_on (h : Y.DependsOnlyOn I) : Y ⊓ agreeOff I ⊔ agreeOn I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    sup_rel_of_rel_of_rel ⟨Setoid.trans' Y e (Setoid.symm' Y (rel_of_agree_on h (agreeOn_splice a b))),
        agreeOff_splice a b⟩ (agreeOn_splice a b)

theorem le_of_inf_agree_on_le_of_disjoint (hY : Y.DependsOnlyOn I) (hDataZ : Z.DependsOnlyOn I) (hd : Disjoint I D) (h : Y ⊓ agreeOn D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ agreeOn D) a (splice I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (rel_of_agree_on hY (agreeOn_splice a b))), agree_off_le_agree_on_of_disjoint hd (agreeOff_splice a b)⟩
  exact Setoid.trans' Z (h hc) (rel_of_agree_on hDataZ (agreeOn_splice a b))

theorem join_at_on (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.joinAt I t).DependsOnlyOn I := le_sup_right

theorem monotone5 (h : x.AdaptedTo I) : Monotone (x.joinAt I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem join_at_of_pos (h : x.AdaptedTo I) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t := sup_eq_left.2 (h.pos t ht)

theorem join_at_lift (ϱ t : ℝ) : (x.lift ϱ I).joinAt I t = x.joinAt I (t - ϱ) := by
  simp only [PartitionPath.joinAt, PartitionPath.lift]
  split_ifs
  · exact inf_agree_off_sup_agree_on (join_at_on x I _)
  · exact sup_eq_left.2 (join_at_on x I _)

theorem join_at_partition_step (h : Y.DependsOnlyOn I) (t : ℝ) : (F Y).joinAt I t = if t ≤ 0 then agreeOn I else if t ≤ 1 then Y else ⊤ := by
  simp only [PartitionPath.joinAt, PartitionPath.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem join_at_top_path (t : ℝ) : (zeroPath : PartitionPath N).joinAt I t = if t ≤ 0 then agreeOn I else ⊤ := by
  simp only [PartitionPath.joinAt, PartitionPath.zeroPath, PartitionPath.F]
  split_ifs <;> first | linarith | simp

theorem join_at_agree_on_step (t : ℝ) : (F (agreeOn I)).joinAt I t = if t ≤ 1 then agreeOn I else ⊤ := by
  simp only [PartitionPath.joinAt, PartitionPath.F]
  split_ifs <;> first | linarith | simp

theorem join_at_neg_step_top (t : ℝ) : (negStep ⊤ I).joinAt I t = if t ≤ -1 then agreeOn I else ⊤ := by
  simp only [PartitionPath.joinAt, PartitionPath.negStep]
  split_ifs
  · simp
  · exact inf_agree_off_sup_agree_on le_top
  · simp

theorem join_at_move {g : Equiv.Perm (Config N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).joinAt I t = (x.joinAt I t).move g := by
  simp only [PartitionPath.joinAt, PartitionPath.move]
  rw [ConfigPartition.move_sup, hg.agreeOn_move.1]

theorem join_at_add_of_disjoint (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').joinAt (I ∪ I') t = x.joinAt I t ⊓ x'.joinAt I' t := by
  simp only [PartitionPath.joinAt, PartitionPath.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ agreeOff I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ agreeOff I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((agree_off_le_agree_on_of_disjoint hd).trans le_sup_right)
      · exact hx'.trans ((agree_off_le_agree_on_of_disjoint hd.symm).trans le_sup_right)
      · exact (agree_on_antitone Finset.subset_union_left).trans le_sup_right
      · exact (agree_on_antitone Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (splice I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (rel_of_agree_on (join_at_on x I t) (agreeOn_splice a b))),
            agreeOff_splice a b⟩
      have hcd : x' t (splice I a b) (splice I' (splice I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, agreeOff_splice _ b⟩
        have hca := Setoid.symm' _ (rel_of_agree_on (join_at_on x' I' t) (agree_off_le_agree_on_of_disjoint hd (agreeOff_splice a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (rel_of_agree_on (join_at_on x' I' t) (agreeOn_splice _ b))))
      refine sup_rel_of_rel_of_rel (sup_rel_of_rel_of_rel hac hcd) (agree_on_iff.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [splice, h1]
      · simp [splice, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((agree_on_antitone Finset.subset_union_left).trans (h.pos t ht'))
      ((agree_on_antitone Finset.subset_union_right).trans (h'.pos t ht')))

theorem join_at_union_of_disjoint (h : x.AdaptedTo I) (hd : Disjoint I D) (t : ℝ) :
    x.joinAt (I ∪ D) t = x.joinAt I t ⊓ (zeroPath : PartitionPath N).joinAt D t := by
  have := join_at_add_of_disjoint h (AuxiliaryTheory.PartitionPath.topPath_adapted (I := D)) hd t
  rwa [AuxiliaryTheory.PartitionPath.add_zero2] at this

theorem comparable_with_agree_on_or_top (hY : Y.DependsOnlyOn I) (p : Prop) [Decidable p] :
    Y ≤ (if p then agreeOn I else ⊤) ∨ (if p then agreeOn I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end AuxiliaryTheory.PartitionQuantiles
