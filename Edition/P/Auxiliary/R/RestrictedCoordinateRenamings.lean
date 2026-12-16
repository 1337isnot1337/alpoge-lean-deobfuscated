/- Reading edition
Restricts configurations to a finite coordinate set, replaces those coordinates, and shows
renamings fixing outside coordinates induce injective permutations of restricted
configurations, preserving partition entropy for suitably measurable partitions.
-/

module
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ConfigRenaming
open PartitionPathRenaming
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (Config N)}

abbrev RestrictedConfig (I : Finset N) : Type := (n : I) → Fin (SizedIndex.size (n : N))

def restrict2 (I : Finset N) (ω : Config N) : RestrictedConfig I := fun n => ω n

def replaceCoords (I : Finset N) (ω : Config N) (a : RestrictedConfig I) : Config N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem agree_on_iff_restrict_eq {ω ω' : Config N} : agreeOn I ω ω' ↔ restrict2 I ω = restrict2 I ω' := Iff.rfl

theorem restrict_replace_coords (ω : Config N) (a : RestrictedConfig I) : restrict2 I (replaceCoords I ω a) = a :=
  funext fun n => dite_eq_left n.2

theorem agree_off_replace_coords (ω : Config N) (a : RestrictedConfig I) : agreeOff I (replaceCoords I ω a) ω :=
  agree_off_iff.2 fun _ hn => dite_eq_right hn

theorem restrict_extend2 (a : RestrictedConfig I) : restrict2 I (extend2 I a) = a :=
  funext fun n => dite_eq_left n.2

theorem agree_off_extend_extend (a b : RestrictedConfig I) : agreeOff I (extend2 I a) (extend2 I b) :=
  agree_off_iff.2 fun _ hn => by simp [extend2, hn]

theorem agree_on_extend_restrict2 (ω : Config N) : agreeOn I (extend2 I (restrict2 I ω)) ω :=
  agree_on_iff.2 fun _ hn => dite_eq_left hn

theorem eq_of_agree_on_and_off {ω ω' : Config N} (h : agreeOn I ω ω') (h' : agreeOff I ω ω') : ω = ω' :=
  funext fun n => if hn : n ∈ I then agree_on_iff.1 h n hn else agree_off_iff.1 h' n hn

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I I') : agreeOff I ≤ agreeOn I' :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

def restrictRenaming (I : Finset N) (g : Equiv.Perm (Config N)) (a : RestrictedConfig I) : RestrictedConfig I :=
  restrict2 I (g (extend2 I a))

theorem restrict_apply2 (hg : Renaming g I) (ω : Config N) : restrict2 I (g ω) = restrictRenaming I g (restrict2 I ω) :=
  agree_on_iff_restrict_eq.1 (hg.2 _ _ ((agreeOn I).symm (agree_on_extend_restrict2 ω)))

theorem restrict_renaming_injective (hg : Renaming g I) : Function.Injective (restrictRenaming I g) := by
  intro a b e
  have hoff : agreeOff I (g (extend2 I a)) (g (extend2 I b)) :=
    (agreeOff I).trans (hg.1 _) ((agreeOff I).trans (agree_off_extend_extend a b) ((agreeOff I).symm (hg.1 _)))
  have := g.injective (eq_of_agree_on_and_off (agree_on_iff_restrict_eq.2 e) hoff)
  rw [← restrict_extend2 a, ← restrict_extend2 b, this]

theorem renaming_eq_of_restrict_eq {g' : Equiv.Perm (Config N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : restrictRenaming I g = restrictRenaming I g') : g = g' :=
  Equiv.ext fun ω => eq_of_agree_on_and_off
    (agree_on_iff_restrict_eq.2 (by rw [restrict_apply2 hg, restrict_apply2 hg', e]))
    ((agreeOff I).trans (hg.1 ω) ((agreeOff I).symm (hg'.1 ω)))

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => (agreeOff I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e => ?_⟩
  refine agree_on_iff_restrict_eq.2 (restrict_renaming_injective hg ?_)
  rw [← restrict_apply2 hg, ← restrict_apply2 hg, g.apply_symm_apply, g.apply_symm_apply]
  exact agree_on_iff_restrict_eq.1 e

def restrictedPerm (hg : Renaming g I) : Equiv.Perm (RestrictedConfig I) :=
  Equiv.ofBijective (restrictRenaming I g) (restrict_renaming_injective hg).bijective_of_finite

theorem agree_on_extend_restricted_perm (hg : Renaming g I) (a : RestrictedConfig I) :
    agreeOn I (extend2 I (restrictedPerm hg a)) (g (extend2 I a)) :=
  agree_on_iff_restrict_eq.2 (restrict_extend2 _)

theorem replace_coords_perm_left_inv (e : Equiv.Perm (RestrictedConfig I)) (ω : Config N) :
    replaceCoords I (replaceCoords I ω (e (restrict2 I ω))) (e.symm (restrict2 I (replaceCoords I ω (e (restrict2 I ω))))) = ω := by
  rw [restrict_replace_coords, Equiv.symm_apply_apply]
  funext n
  simp only [replaceCoords, restrict2]
  split_ifs <;> rfl

def liftRestrictedPerm (I : Finset N) (e : Equiv.Perm (RestrictedConfig I)) : Equiv.Perm (Config N) where
  toFun ω := replaceCoords I ω (e (restrict2 I ω))
  invFun ω := replaceCoords I ω (e.symm (restrict2 I ω))
  left_inv := replace_coords_perm_left_inv e
  right_inv := replace_coords_perm_left_inv e.symm

theorem restrict_lift_restricted_perm (e : Equiv.Perm (RestrictedConfig I)) (ω : Config N) :
    restrict2 I (liftRestrictedPerm I e ω) = e (restrict2 I ω) :=
  restrict_replace_coords ω _

theorem renaming_lift_restricted_perm (e : Equiv.Perm (RestrictedConfig I)) : Renaming (liftRestrictedPerm I e) I :=
  ⟨fun ω => agree_off_replace_coords ω _, fun ω ω' h => agree_on_iff_restrict_eq.2 (by
    rw [restrict_lift_restricted_perm, restrict_lift_restricted_perm, agree_on_iff_restrict_eq.1 h])⟩

theorem on_iff_of_relations_eq {Y : ConfigPartition N} (hY : Y.DependsOnlyOn I) {a a' b b' : Config N} (ha : agreeOn I a a') (hb : agreeOn I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h => Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h => Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

theorem move_preserves_support_and_count (hg : Renaming g I) {Y : ConfigPartition N} (hY : Y.DependsOnlyOn I) : partitionEntropy I (Y.move g) = partitionEntropy I Y := by
  set σ := restrictedPerm (renaming_symm hg)
  have key : ∀ a b, Y.move g (extend2 I a) (extend2 I b) ↔ Y (extend2 I (σ a)) (extend2 I (σ b)) :=
    fun a b => on_iff_of_relations_eq hY ((agreeOn I).symm (agree_on_extend_restricted_perm _ a))
      ((agreeOn I).symm (agree_on_extend_restricted_perm _ b))
  refine Fintype.expect_equiv σ _ _ fun a => ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b => ?_)
  simpa using key a b

theorem exists_perm_of_fiber_card_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b => ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end AuxiliaryTheory.ConfigRenaming
