/- Reading edition
Shows that finite renamings move agreement relations to disjoint index sets and preserve
empirical probabilities, and that additive partition entropy yields independence and
renamings realizing configurations on disjoint supports.
-/

module
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
import P.Auxiliary.E.EntropyEqualityCases
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionRenaming

theorem exists_disjoint_support_renaming (I : Finset CoordSlot) : ∃ (I' : Finset CoordSlot) (g : finiteRenamingGroup CoordSlot), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (agreeOn I).move g.1 = agreeOn I' ∧ (agreeOff I).move g.1 = agreeOff I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := exists_renaming I I
  obtain ⟨g, hg, -, hm⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N}

private theorem prob_renaming {g : Equiv.Perm (Config N)} (hg : Renaming g I) (p : Config N → Prop) :
    FiniteEntropy.prob (fun a => p (g (extend2 I a))) = FiniteEntropy.prob fun a => p (extend2 I a) := by
  classical
  have key : ∀ a, g (extend2 I a) = extend2 I fun n => g (extend2 I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [extend2, hn]
    · rw [PartitionPathRenaming.agree_off_iff.1 (hg.1 _) n hn]; simp [extend2, hn]
  have inj : Function.Injective fun a (n : I) => g (extend2 I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extend2 I) e).trans (key b).symm))
    funext n; simpa [extend2, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extend2 I a) = extend2 I (e a) from key, FiniteEntropy.prob]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem prob_pair_eq_mul_of_partition_add {α β : Type} (f : Config N → α) (f' : Config N → β)
    (h : partitionEntropy I (Setoid.ker f ⊓ Setoid.ker f') = partitionEntropy I (Setoid.ker f) + partitionEntropy I (Setoid.ker f')) (a : α) (b : β) :
    FiniteEntropy.prob (fun c => (f (extend2 I c), f' (extend2 I c)) = (a, b)) =
      FiniteEntropy.prob (fun c => f (extend2 I c) = a) * FiniteEntropy.prob fun c => f' (extend2 I c) = b := by
  have hH : ∀ {γ : Type} (u : Config N → γ), partitionEntropy I (Setoid.ker u) = FiniteEntropy.H fun c => u (extend2 I c) :=
    fun u => (entropy_eq_quotient_entropy I _).trans (FiniteEntropy.entropy_eq_of_same_fibers fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using FiniteEntropy.prob_inter_eq_mul_of_entropy_add (by rw [← hp, ← hH, ← hH, h]) a b

theorem exists_renaming_fix_and_move {Y Y' : ConfigPartition N} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I) {g : Equiv.Perm (Config N)}
    (hg : Renaming g I) (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y')
    (h' : partitionEntropy I (Y ⊓ Y'.move g) = partitionEntropy I Y + partitionEntropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : ConfigPartition N) (p : Equiv.Perm (Config N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := exists_renaming_of_fiberCount_eq I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.move_preserves_support_and_count hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := prob_pair_eq_mul_of_partition_add (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := prob_pair_eq_mul_of_partition_add (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have hQuotSymm := prob_renaming (g := g.symm) hg.inv2 fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 hQuotSymm
      rw [← hQuotSymm, ← e2] at e1
      unfold FiniteEntropy.prob at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem exists_move_to_disjoint_support {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : finiteRenamingGroup CoordSlot) (I' : Finset CoordSlot), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).DependsOnlyOn I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := exists_disjoint_support_renaming I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have hOnUnion : ∀ {Z : ConfigPartition CoordSlot}, Z.DependsOnlyOn I → Z.DependsOnlyOn (I ∪ I') := fun hOnI => (PartitionPathRenaming.agree_on_antitone sub).trans hOnI
  have hMoveOn : (Y'.move g.1).DependsOnlyOn I' := (hf ▸ (ConfigPartition.move_le_move_iff g.1).2 hY' : agreeOn I' ≤ _)
  obtain ⟨k, hk, hFix, hMove⟩ := exists_renaming_fix_and_move (hOnUnion hY) (hOnUnion hY') hg
    (by rw [entropy_eq_of_support_subset sub (le_inf hY hY'), entropy_eq_of_support_subset sub hY, entropy_eq_of_support_subset sub hY', h])
    (by rw [entropy_inf_of_disjoint_support hd hY hMoveOn, entropy_eq_of_support_subset sub hY,
      entropy_eq_of_support_subset Finset.subset_union_right hMoveOn])
  exact ⟨⟨k, _, hk⟩, I', hd, hFix, hMove ▸ hMoveOn⟩

end AuxiliaryTheory.PartitionRenaming
