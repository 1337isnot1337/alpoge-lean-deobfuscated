/- Reading edition
Constructs finite renamings realizing the zeroth copy on prescribed indices and relates
their configuration actions to adapted partition paths, agreement, and conjugation.
-/

module
public import P.Auxiliary.L.LocalRenamingPermutationGroups
public import P.Auxiliary.L.LabelPreservingSwapPermutations
public import P.Auxiliary.R.RestrictedCoordinateRenamings
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
public import P.Auxiliary.S.SubmoduleSystemsAndGeneration

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CopyRenamings

open AuxiliaryTheory

universe u

section Aux5

theorem agree_on_iff {I : Finset CoordSlot} {a b : Config CoordSlot} : agreeOn I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold agreeOn
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem agree_off_iff {I : Finset CoordSlot} {a b : Config CoordSlot} : agreeOff I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold agreeOff
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm CoordSlot} {s : Equiv.Perm (Config CoordSlot)}

theorem symm_apply_val (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s ω (σ n) : ℕ) = ω n) (ω : Config CoordSlot) (n : CoordSlot) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem apply_eq_apply_symm_of_apply_perm (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s ω (σ n) : ℕ) = ω n) (ω : Config CoordSlot) (m : CoordSlot) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (ConfigRenaming.config_val_congr (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem copy_zero_eq_move_of_agree {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (hx : x.AdaptedTo I)
    (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) :
    x.copyFiltration 0 = x.move s := by
  have hUpperCompanionRel : ∀ ω : Config CoordSlot, agreeOn I (s.symm ω) (CoordSlot.upper_companion 0 ω) := fun ω =>
    agree_on_iff.2 fun n hn => Fin.ext ((symm_apply_val hs ω n).trans (ConfigRenaming.config_val_congr ω (hσ n hn)))
  have hoff : ∀ ω ω' : Config CoordSlot,
      agreeOff I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (CoordSlot.copyIndex 0), ω m = ω' m := by
    intro ω ω'
    rw [agree_off_iff]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [symm_apply_val hs, symm_apply_val hs] at e
      exact Fin.ext ((ConfigRenaming.config_val_congr ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (ConfigRenaming.config_val_congr ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (CoordSlot.copyIndex 0) := by
        intro hm
        obtain ⟨k, hk, hImageEq19⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at hImageEq19
        obtain rfl := σ.injective hImageEq19
        exact hn hk
      exact Fin.ext ((symm_apply_val hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (symm_apply_val hs ω' n).symm))
  have hCompanionRelIff : ∀ ω ω' : Config CoordSlot, (agreeOff I (CoordSlot.upper_companion 0 ω) (CoordSlot.upper_companion 0 ω') ∧ CoordSlot.agreeOutsideCopy 0 ω ω') ↔
      ∀ m ∉ I.image (CoordSlot.copyIndex 0), ω m = ω' m := by
    intro ω ω'
    rw [agree_off_iff]
    unfold CoordSlot.agreeOutsideCopy
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, CoordSlot.copyIndex 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, hImageEq19⟩ := Finset.mem_image.1 hm
        rw [(CoordSlot.copyIndex_inj hImageEq19).2] at hk
        exact hk
      · obtain ⟨k, -, hImageEq19⟩ := Finset.mem_image.1 hm
        exact m.2 k hImageEq19
  funext t
  by_cases ht : t ≤ 0
  · have hY : ConfigPartition.DependsOnlyOn (x.joinAt I t) I := by
      show agreeOn I ≤ x t ⊔ agreeOn I
      exact le_sup_right
    simp only [PartitionPath.copyFiltration, PartitionPath.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : ConfigPartition CoordSlot, ConfigPartition.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← ConfigRenaming.on_iff_of_relations_eq hY (hUpperCompanionRel ω) (hUpperCompanionRel ω'), hoff, and_assoc, hCompanionRelIff]
  · have hY : ConfigPartition.DependsOnlyOn (x t) I := hx.pos t (not_le.1 ht)
    simp only [PartitionPath.copyFiltration, PartitionPath.move, if_neg ht]
    rw [show ∀ Y : ConfigPartition CoordSlot, ConfigPartition.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (ConfigRenaming.on_iff_of_relations_eq hY (hUpperCompanionRel ω) (hUpperCompanionRel ω')).symm

theorem renaming_inv_mul_of_agree {I S₀ S₁ : Finset CoordSlot} {σ' : Equiv.Perm CoordSlot} {s' : Equiv.Perm (Config CoordSlot)}
    (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (hFixOutside3 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have hValEq14 : ∀ (ω : Config CoordSlot) (n : CoordSlot), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (symm_apply_val hs (s' ω) n).trans (apply_eq_apply_symm_of_apply_perm hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [hFixOutside3 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => agree_off_iff.2 fun n hn => Fin.ext ((hValEq14 ω n).trans (ConfigRenaming.config_val_congr ω (hπ n hn))),
    fun ω ω' h => agree_on_iff.2 fun n hn => ?_⟩
  have hPermMemDiff : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((hValEq14 ω n).trans ((congrArg Fin.val (agree_on_iff.1 h _ hPermMemDiff)).trans (hValEq14 ω' n).symm))

theorem renaming_conj_of_move_agreement {I' : Finset CoordSlot} {g : Equiv.Perm (Config CoordSlot)}
    (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have hValEq14 : ∀ (ω : Config CoordSlot) (n : CoordSlot), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    symm_apply_val hs (g (s ω)) n
  refine ⟨fun ω => agree_off_iff.2 fun n hn => Fin.ext ?_, fun ω ω' h => agree_on_iff.2 fun n hn => Fin.ext ?_⟩
  · have hSigmaNotMem : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [hValEq14, agree_off_iff.1 (hg.1 (s ω)) _ hSigmaNotMem, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have hPermRel : agreeOn I' (s ω) (s ω') := agree_on_iff.2 fun k hk => Fin.ext (by
      rw [apply_eq_apply_symm_of_apply_perm hs, apply_eq_apply_symm_of_apply_perm hs]
      exact congrArg Fin.val (agree_on_iff.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [hValEq14, hValEq14, σ.apply_symm_apply, agree_on_iff.1 (hg.2 _ _ hPermRel) m hm]

end Aux5

theorem generated_mono2 {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : SubmoduleModel.Generated 𝒱 ι S := by
  induction hS with
  | gen hU => exact SubmoduleModel.Generated.gen (h hU)
  | bot ι => exact SubmoduleModel.Generated.bot ι
  | inf _ _ ihx2 hIndRight => exact SubmoduleModel.Generated.inf ihx2 hIndRight
  | sup _ _ ihx2 hIndRight => exact SubmoduleModel.Generated.sup ihx2 hIndRight
  | map t _ ih => exact SubmoduleModel.Generated.map t ih
  | comap t _ ih => exact SubmoduleModel.Generated.comap t ih

theorem exists_renaming_copy_zero (I : Finset CoordSlot) : ∃ (σ : Equiv.Perm CoordSlot) (s : finiteRenamingGroup CoordSlot) (S : Finset CoordSlot),
    (∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := ConfigRenaming.exists_finite_perm_extending_inj I (CoordSlot.copyIndex 0)
    (fun a _ b _ h => (CoordSlot.copyIndex_inj h).2) (fun n _ => rfl)
  have hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨ConfigRenaming.permuteCoords σ hσ, (⟨S, ConfigRenaming.renaming_permute_coords hσ hS⟩ : IsLocalRenaming (ConfigRenaming.permuteCoords σ hσ))⟩, S,
    ConfigRenaming.permute_coords_apply_val hσ, hI, hS⟩

end ZetaTheory.ScalarExtensionEquiv.CopyRenamings
