/- Reading edition
Proves that renamings supported on disjoint sets fix outside coordinates and commute,
defines restricted stabilizer subgroups of the finite renaming group, and establishes
their membership criterion, monotonicity and conjugation properties.
-/

module

public import P.Auxiliary.L.LocalRenamingPermutationGroups

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace ConeGeometry2

private theorem agree_on_of_forall_mem {I : Finset CoordSlot} {ω ω' : Config CoordSlot} (h : ∀ n ∈ I, ω n = ω' n) :
    agreeOn I ω ω' := funext fun n => h n n.2

theorem renaming_apply_of_notMem {g : Equiv.Perm (Config CoordSlot)} {S : Finset CoordSlot} (hg : Renaming g S)
    (ω : Config CoordSlot) {n : CoordSlot} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem renaming_agree_on_disjoint {g : Equiv.Perm (Config CoordSlot)} {S I : Finset CoordSlot} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : Config CoordSlot) : agreeOn I (g ω) ω :=
  agree_on_of_forall_mem fun _ hn => renaming_apply_of_notMem hg ω (Finset.disjoint_right.1 hd hn)

private theorem commute_apply_off_right {g h : Equiv.Perm (Config CoordSlot)} {S T : Finset CoordSlot} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : Config CoordSlot) {n : CoordSlot} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (renaming_agree_on_disjoint hh hd.symm ω)) ⟨n, hS⟩).trans
      (renaming_apply_of_notMem hh _ hn).symm
  · simp [renaming_apply_of_notMem hg _ hS, renaming_apply_of_notMem hh _ hn]

theorem disjoint_renamings_commute {g h : Equiv.Perm (Config CoordSlot)} {S T : Finset CoordSlot} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (commute_apply_off_right hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact commute_apply_off_right hg hh hd ω hn

theorem renaming_conj_of_move_agreement {s g : Equiv.Perm (Config CoordSlot)} {T T' : Finset CoordSlot} (hg : Renaming g T)
    (hWidthPos3 : (agreeOn T).move s = agreeOn T') (hoff : (agreeOff T).move s = agreeOff T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← hWidthPos3, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem agree_on_antitone {I J : Finset CoordSlot} (h : I ⊆ J) : agreeOn J ≤ agreeOn I :=
  fun _ _ hab => agree_on_of_forall_mem fun n hn => congrFun hab ⟨n, h hn⟩

theorem stabilizer_mono {Z Z' : ConfigPartition CoordSlot} (h : Z ≤ Z') : diagonal_equalizer_stable Z ≤ diagonal_equalizer_stable Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset CoordSlot)

def restrictedStabilizer (S : Finset CoordSlot) : Subgroup (finiteRenamingGroup CoordSlot) :=
  diagonal_equalizer_stable (agreeOn (I ∩ I')) ⊓ (renamingSubgroup (S \ (I \ I'))).subgroupOf (finiteRenamingGroup CoordSlot)

variable {I I'}

theorem mem_restricted_stabilizer_iff {S : Finset CoordSlot} {g : finiteRenamingGroup CoordSlot} :
    g ∈ restrictedStabilizer I I' S ↔ g ∈ diagonal_equalizer_stable (agreeOn (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem restricted_stabilizer_mono : Monotone (restrictedStabilizer I I') := fun _ _ hST _ hg =>
  mem_restricted_stabilizer_iff.2 ⟨(mem_restricted_stabilizer_iff.1 hg).1,
    (mem_restricted_stabilizer_iff.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem restricted_stabilizer_le_stabilizer (S : Finset CoordSlot) : restrictedStabilizer I I' S ≤ diagonal_equalizer_stable (agreeOn I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := mem_restricted_stabilizer_iff.1 hg
  refine agree_on_of_forall_mem fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact renaming_apply_of_notMem h₂ ω (by simp [hn, hn'])

theorem exists_centralizing_conjugator (S : Finset CoordSlot) {g : finiteRenamingGroup CoordSlot} (hg : g ∈ diagonal_equalizer_stable (agreeOn (I ∩ I'))) :
    ∃ s : finiteRenamingGroup CoordSlot, s ∈ diagonal_equalizer_stable (agreeOn I') ∧ (∀ h ∈ restrictedStabilizer I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ restrictedStabilizer I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := exists_renaming (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, hTSpec⟩ :=
    exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : finiteRenamingGroup CoordSlot := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ diagonal_equalizer_stable (agreeOn (I ∩ I')) :=
    fun ω => renaming_agree_on_disjoint ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => renaming_agree_on_disjoint ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine disjoint_renamings_commute ht (mem_restricted_stabilizer_iff.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine mem_restricted_stabilizer_iff.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (renaming_conj_of_move_agreement hB (hTSpec B).1 (hTSpec B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun hMem => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ hMem) (by simp [hn])

end ConeGeometry2
end AuxiliaryTheory
