/- Reading edition
Shows permutations of configurations supported on finite index sets form subgroups whose
finitely generated subgroups are finite, and constructs renamings matching fiber counts
and realizing copy filtrations as moved partition paths.
-/

module
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.R.RestrictedCoordinateRenamings
import P.Auxiliary.L.LabelPreservingSwapPermutations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section ImportedGeneralCase
variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (Config N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := PartitionPathRenaming.renaming_mono h le
theorem Renaming.mul {g h : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (agreeOff I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.inv2 {g : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  ConfigRenaming.renaming_symm hg
theorem Renaming.one2 (I : Finset N) : Renaming (1 : Equiv.Perm (Config N)) I :=
  ⟨fun ω => (agreeOff I).refl' ω, fun _ _ e => e⟩
theorem IsLocalRenaming.mul {g h : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) (hh : IsLocalRenaming h) :
    IsLocalRenaming (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, hIndexJ⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hIndexJ.mono Finset.subset_union_right)⟩

def renamingSubgroup (I : Finset N) : Subgroup (Equiv.Perm (Config N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.one2 I
  inv_mem' := Renaming.inv2

def finiteRenamingGroup (N : Type) [SizedIndex N] [DecidableEq N] : Subgroup (Equiv.Perm (Config N)) where
  carrier := {g | IsLocalRenaming g}
  mul_mem' := IsLocalRenaming.mul
  one_mem' := ⟨∅, Renaming.one2 ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv2⟩

theorem finite_renamingSubgroup (I : Finset N) : Finite (renamingSubgroup I) :=
  Finite.of_injective (fun g : renamingSubgroup I => ConfigRenaming.restrictedPerm (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (ConfigRenaming.renaming_eq_of_restrict_eq a.2 b.2 (congrArg DFunLike.coe h))
theorem finiteRenamingGroup.finite_closure_finset (s : Finset (finiteRenamingGroup N)) : Finite (Subgroup.closure (s : Set (finiteRenamingGroup N))) := by
  choose J hIndexJ using fun g : finiteRenamingGroup N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (finiteRenamingGroup N) := (renamingSubgroup (s.biUnion J)).comap (finiteRenamingGroup N).subtype
  have hle : Subgroup.closure (s : Set (finiteRenamingGroup N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (hIndexJ g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (finite_renamingSubgroup _) (fun g : H => (⟨g.1.1, g.2⟩ : renamingSubgroup (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : renamingSubgroup (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem exists_renaming_of_perm (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (SizedIndex.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨ConfigRenaming.liftRestrictedPerm I e, ConfigRenaming.renaming_lift_restricted_perm e, fun ω n => congrFun (ConfigRenaming.restrict_lift_restricted_perm e ω) n⟩

theorem ConfigPartition.move_one (Y : ConfigPartition N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem ConfigPartition.move_mul (g h : Equiv.Perm (Config N)) (Y : ConfigPartition N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem ConfigPartition.move_inf (g : Equiv.Perm (Config N)) (Y Y' : ConfigPartition N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (PartitionPathRenaming.moveOrderIso g).map_inf Y Y'
theorem ConfigPartition.move_sup (g : Equiv.Perm (Config N)) (Y Y' : ConfigPartition N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (PartitionPathRenaming.moveOrderIso g).map_sup Y Y'
theorem ConfigPartition.move_le_move_iff (g : Equiv.Perm (Config N)) {Y Y' : ConfigPartition N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (PartitionPathRenaming.moveOrderIso g).le_iff_le
theorem Renaming.agreeOn_move {g : Equiv.Perm (Config N)} {I : Finset N} (h : Renaming g I) :
    (agreeOn I).move g = agreeOn I ∧ (agreeOff I).move g = agreeOff I :=
  ⟨PartitionPathRenaming.move_order_iso_agree_on h (ConfigRenaming.renaming_symm h), PartitionPathRenaming.move_order_iso_agree_off (ConfigRenaming.renaming_symm h)⟩
theorem Renaming.move_eq_of_disjoint_support {g : Equiv.Perm (Config N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : ConfigPartition N} (hY : Y.DependsOnlyOn I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (ConfigRenaming.agree_off_le_agree_on_of_disjoint hd ((ConfigRenaming.renaming_symm h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.move_preserves_support_and_count {g : Equiv.Perm (Config N)} {I : Finset N} (h : Renaming g I) {Y : ConfigPartition N}
    (hY : Y.DependsOnlyOn I) : (Y.move g).DependsOnlyOn I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨fun a b e => hY ((ConfigRenaming.renaming_symm h).2 a b e), ConfigRenaming.move_preserves_support_and_count h hY⟩
theorem PartitionPath.move_one (x : PartitionPath N) : x.move 1 = x := funext fun t => ConfigPartition.move_one (x t)
theorem PartitionPath.move_mul (g h : Equiv.Perm (Config N)) (x : PartitionPath N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => ConfigPartition.move_mul g h (x t)

open Classical in
def fiberCount {α : Type} (I : Finset N) (f : Config N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (SizedIndex.size (n : N)) => f (extend2 I b) = a).card
theorem exists_renaming_of_fiberCount_eq {α : Type} (I : Finset N) (f f' : Config N → α) (hf : ConfigPartition.DependsOnlyOn (Setoid.ker f) I)
    (hf' : ConfigPartition.DependsOnlyOn (Setoid.ker f') I) (h : ∀ a, fiberCount I f a = fiberCount I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold fiberCount at h
  obtain ⟨e, he⟩ := ConfigRenaming.exists_perm_of_fiber_card_eq (fun b => f (extend2 I b)) (fun b => f' (extend2 I b))
    fun a => by convert h a
  refine ⟨ConfigRenaming.liftRestrictedPerm I e, ConfigRenaming.renaming_lift_restricted_perm e, fun ω => ?_⟩
  have h₁ : agreeOn I (ConfigRenaming.liftRestrictedPerm I e ω) (extend2 I (e (ConfigRenaming.restrict2 I ω))) :=
    ConfigRenaming.agree_on_iff_restrict_eq.2 (by rw [ConfigRenaming.restrict_lift_restricted_perm, ConfigRenaming.restrict_extend2])
  exact (hf' h₁).trans ((he _).trans (hf (ConfigRenaming.agree_on_extend_restrict2 ω)))
theorem exists_renaming_of_index_perm (σ : Equiv.Perm N) (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (agreeOn I).move g = agreeOn (I.image σ) ∧ (agreeOff I).move g = agreeOff (I.image σ) :=
  ⟨ConfigRenaming.permuteCoords σ hσ, ConfigRenaming.renaming_permute_coords hσ hS, ConfigRenaming.permute_coords_apply_val hσ,
    fun I => ⟨ConfigRenaming.move_agree_on_permute_coords hσ I, ConfigRenaming.move_agree_off_permute_coords hσ I⟩⟩
end ImportedGeneralCase

theorem related_mul (Z : ConfigPartition CoordSlot) {g h : finiteRenamingGroup CoordSlot} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem related_inv (Z : ConfigPartition CoordSlot) {g : finiteRenamingGroup CoordSlot} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def diagonal_equalizer_stable (Z : ConfigPartition CoordSlot) : Subgroup (finiteRenamingGroup CoordSlot) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => related_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => related_inv Z hg

theorem exists_renaming (J A : Finset CoordSlot) : ∃ σ : Equiv.Perm CoordSlot, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := ConfigRenaming.exists_renaming J A

def CoordSlot.copyIndex (c : ℕ) (n : CoordSlot) : CoordSlot := (n.1, Nat.pair c n.2)
theorem CoordSlot.copyIndex_inj {c c' : ℕ} {n n' : CoordSlot} (h : CoordSlot.copyIndex c n = CoordSlot.copyIndex c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def CoordSlot.upper_companion (c : ℕ) (ω : Config CoordSlot) : Config CoordSlot := fun n => ω (CoordSlot.copyIndex c n)
def CoordSlot.agreeOutsideCopy (c : ℕ) : ConfigPartition CoordSlot := Setoid.ker fun (ω : Config CoordSlot) (n : {n // ∀ m, CoordSlot.copyIndex c m ≠ n}) => ω n
def PartitionPath.copyFiltration (c : ℕ) (x : PartitionPath CoordSlot) : PartitionPath CoordSlot := fun t =>
  if t ≤ 0 then Setoid.comap (CoordSlot.upper_companion c) (x t) ⊓ CoordSlot.agreeOutsideCopy c else Setoid.comap (CoordSlot.upper_companion c) (x t)

private theorem comap_inf_agreeOutsideCopy (c : ℕ) (I : Finset CoordSlot) :
    Setoid.comap (CoordSlot.upper_companion c) (agreeOff I) ⊓ CoordSlot.agreeOutsideCopy c = agreeOff (I.image (CoordSlot.copyIndex c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => PartitionPathRenaming.agree_off_iff.2 fun m hm => ?_, fun h => ⟨PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, CoordSlot.copyIndex c n = m) with ⟨n, rfl⟩ | hc
    · exact PartitionPathRenaming.agree_off_iff.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine PartitionPathRenaming.agree_off_iff.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((CoordSlot.copyIndex_inj e).2 ▸ hn')
  · exact funext fun m => PartitionPathRenaming.agree_off_iff.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem exists_renaming_realizing_copy (c : ℕ) (I : Finset CoordSlot) : ∃ g : finiteRenamingGroup CoordSlot,
    (agreeOn I).move g.1 = agreeOn (I.image (CoordSlot.copyIndex c)) ∧ (agreeOff I).move g.1 = agreeOff (I.image (CoordSlot.copyIndex c)) ∧
      ∀ x : PartitionPath CoordSlot, x.AdaptedTo I → x.copyFiltration c = x.move g.1 := by
  obtain ⟨σ, S, hSigmaSpec, hSigmaEqCopyIndex, hLeS⟩ := ConfigRenaming.exists_finite_perm_extending_inj I (CoordSlot.copyIndex c)
    (fun a _ b _ e => (CoordSlot.copyIndex_inj e).2) fun _ _ => rfl
  have hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hSigmaSpec]
  obtain ⟨g, hg, hActionSpec, hActionOnSets⟩ := exists_renaming_of_index_perm σ hσ S hLeS
  have hImageEqCopyIndex : I.image σ = I.image (CoordSlot.copyIndex c) := Finset.image_congr fun n hn => hSigmaEqCopyIndex n hn
  obtain ⟨hOnImage, hoff⟩ := hActionOnSets I
  rw [hImageEqCopyIndex] at hOnImage hoff
  have key : ∀ a, agreeOn I (g.symm a) (CoordSlot.upper_companion c a) := fun a => PartitionPathRenaming.agree_on_iff.2 fun n hn => Fin.ext <| by
    have k := hActionSpec (g.symm a) n
    rw [Equiv.apply_symm_apply, hSigmaEqCopyIndex n hn] at k
    exact k.symm
  have hComapEqMove : ∀ R : ConfigPartition CoordSlot, R.DependsOnlyOn I → Setoid.comap (CoordSlot.upper_companion c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (ConfigRenaming.on_iff_of_relations_eq hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, hOnImage, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = ConfigPartition.move g (x t)
  split_ifs with ht
  · have hR : (x.joinAt I t).DependsOnlyOn I := show agreeOn I ≤ x t ⊔ agreeOn I from le_sup_right
    have hc : ∀ A B : ConfigPartition CoordSlot, Setoid.comap (CoordSlot.upper_companion c) (A ⊓ B) =
        Setoid.comap (CoordSlot.upper_companion c) A ⊓ Setoid.comap (CoordSlot.upper_companion c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, ConfigPartition.move_inf, hoff, hc, inf_assoc, comap_inf_agreeOutsideCopy, hComapEqMove _ hR]
  · exact hComapEqMove _ (hx.pos t (lt_of_not_ge ht))
end AuxiliaryTheory
