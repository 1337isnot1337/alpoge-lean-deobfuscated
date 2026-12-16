/- Reading edition
Constructs independent uniform variables on fresh coordinate blocks, realizes conditional
distributions, and proves that coordinate renamings match and split blocks representing
nondegenerate variables.
-/

module

public import P.PrimeCoordinates.L.LocalRenamingsAndDisjointSupports
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {Γ Δ Θ : Type}

namespace Locality
theorem copySupport_is_iff_ker_eq_agreeOn {J : Finset CoordSlot} {E : SampleDomain →
    Γ} : (CoordBlock.ofFinset J).Is E ↔ Setoid.ker E = agreeOn J := Iff.rfl

theorem dependsOn_of_copySupport_is {J : Finset CoordSlot} {E : SampleDomain →
    Γ} (h : (CoordBlock.ofFinset J).Is E) : DependsOn E (J : Set CoordSlot) :=
  dependsOn_iff_kerOn.2 (copySupport_is_iff_ker_eq_agreeOn.1 h).ge

theorem nondegenerate_of_copySupport_card [Fintype Γ] {J : Finset CoordSlot} {E : SampleDomain →
    Γ} (h : (CoordBlock.ofFinset J).Is E)
    (card : Fintype.card (localConfig J) = Fintype.card Γ) : Uniform2 E := by
  have inj : Function.Injective fun x => E (extend2 J x) := fun x y e => by
    have : agreeOn J (extend2 J x) (extend2 J y) := (copySupport_is_iff_ker_eq_agreeOn.1 h).le e
    exact (restrict_extend J x).symm.trans (Eq.trans this (restrict_extend J y))
  have := uniform_comp_equiv (coordinate_restriction_uniform J) (Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, apply_extend_restrict (dependsOn_of_copySupport_is h)] using this

theorem card_singleton_coordinates {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (localConfig {digitIndex q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {digitIndex q l} fun n => Fintype.card (Fin (SizedIndex.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem exists_disjoint_coordinates_card (I : Finset CoordSlot) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset CoordSlot, Disjoint I J ∧ Fintype.card (localConfig J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{digitIndex q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    card_singleton_coordinates hq l⟩
end Locality

theorem exists_disjoint_uniform_copy (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordSlot) :
    ∃ (E : SampleDomain → Γ) (J : Finset CoordSlot), Disjoint I J ∧ Uniform2 E ∧ (CoordBlock.ofFinset J).Is E := by
  obtain ⟨J, hd, card⟩ := Locality.exists_disjoint_coordinates_card I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (restrictTo J ω), J, hd, Locality.uniform_comp_equiv (coordinate_restriction_uniform J) e,
      Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem exists_uniform_indep (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → Δ} (h : Loc Z) :
    ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, hIndexJ⟩ := exists_disjoint_uniform_copy Γ I
  ⟨E, hE, indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is hIndexJ) hI hd.symm⟩

namespace Locality
theorem subtype_prob_mul_prob {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    FiniteEntropy.prob (fun x : {x // p x} => q x) * FiniteEntropy.prob p = FiniteEntropy.prob fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold FiniteEntropy.prob
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem exists_fresh_conditional_samples {Z' : SampleDomain → Δ} {E : SampleDomain → Θ} (h' : Loc Z') (hE :
    Loc E) (I : Finset CoordSlot) :
    ∃ (φ : Set.range E → SampleDomain → Δ) (J : Finset CoordSlot), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set CoordSlot)) ∧
      ∀ e z, prob (fun ω => φ e ω = z) * prob (fun ω => E ω = e) = prob fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := exists_common_dependence h' hE
  have := hE.finite_range2.fintype
  let fib : Set.range E → Type := fun e => {x : localConfig K // E (extend2 K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨restrictTo K ω, (apply_extend_restrict hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, hIndexJ⟩ := exists_disjoint_uniform_copy (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extend2 K (T ω e).1), J, hd,
    fun e => dependsOn_of_determined (dependsOn_of_copySupport_is hIndexJ) (determined_comp T fun t =>
        Z' (extend2 K (t e).1)), fun e z => ?_⟩
  rw [prob_uniform_pred ((uniform_family_iff (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extend2 K x.1) = z,
    prob_eq_local (dependsOn_of_determined hK (determined_comp E (· = e.1))),
    prob_eq_local (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact subtype_prob_mul_prob (fun x => E (extend2 K x) = e) fun x => Z' (extend2 K x) = z
end Locality

theorem condIndep.exists_renaming_fresh_coords {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {E : SampleDomain →
    Θ} (h : condIndep Z Z' E) (hE : determinedBy E Z)
    {I : Finset CoordSlot} (hI : DependsOn Z (I : Set CoordSlot)) : ∃ (g : RenamingGroup) (I₁ : Finset CoordSlot), Disjoint I I₁ ∧
      rename2 g Z = Z ∧ determinedBy (rename2 g Z') (pair2 E (restrictTo I₁)) := by
  obtain ⟨hZLocal, hZ', hELocal, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := Locality.exists_fresh_conditional_samples hZ' hELocal I
  let Y : SampleDomain → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : determinedBy Y (pair2 E (restrictTo J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (PartitionPathRenaming.agree_on_iff.1 (congrArg Prod.snd e))
  have hPairRelation : SameLaw (pair2 Z Z') (pair2 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ sample, Z sample = c
    swap
    · rw [Locality.prob_eq_zero fun ω hω => hc ⟨ω, hω.1⟩, Locality.prob_eq_zero fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨sample, rfl⟩ := hc
    have e₁ : prob (fun ω => Z ω = Z sample ∧ Z' ω = z) = prob fun ω => Z ω = Z sample ∧ Z' ω = z ∧ E ω = E sample :=
      Locality.prob_congr fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : prob (fun ω => Z ω = Z sample ∧ E ω = E sample) = prob fun ω => Z ω = Z sample :=
      Locality.prob_congr fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : prob (fun ω => Z ω = Z sample ∧ Y ω = z) = prob fun ω => Z ω = Z sample ∧ φ ⟨E sample, sample, rfl⟩ ω = z :=
      Locality.prob_congr fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E sample, sample, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (Locality.prob_pos_of_mem (A := fun ω => E ω = E sample) (hELocal.comp (· = E sample)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indep_of_disjoint_supports hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := Locality.conj_pair (hZLocal.pair2 hZ') (hZLocal.pair2 ((hELocal.pair2
      (Locality.loc_restrict J)).of_determined hY)) hPairRelation
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace Locality
theorem is_move {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.Is Z) (g : RenamingGroup) : (B.move g).Is (rename2 g Z) :=
  congrArg (ConfigPartition.move g.1) h
theorem depends_on_block_move {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.refinesBlock Z) (g :
    RenamingGroup) : (B.move g).refinesBlock (rename2 g Z) :=
  PartitionPathRenaming.monotone_move g.1 h
theorem depends_off_block_move {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.isLocalOffBlock Z) (g :
    RenamingGroup) : (B.move g).isLocalOffBlock (rename2 g Z) :=
  ⟨h.1.rename2 g, PartitionPathRenaming.monotone_move g.1 h.2⟩
theorem move_inv_eq_copySupport (B : CoordBlock) : B.move B.g⁻¹ = CoordBlock.ofFinset B.I := by
  rw [CoordBlock.move, inv_mul_cancel, CoordBlock.ofFinset]

theorem depends_off_of_disjoint {I J : Finset CoordSlot} (hd : Disjoint I J) {Z : SampleDomain →
    Γ} (h : DependsOn Z (J : Set CoordSlot)) :
    (CoordBlock.ofFinset I).isLocalOffBlock Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => PartitionPathRenaming.agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem agreeOff_eq_inf_of_disjoint {I J : Finset CoordSlot} (hd : Disjoint I J) : agreeOff I = agreeOn J ⊓ agreeOff (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (PartitionPathRenaming.agree_off_mono Finset.subset_union_left)) ?_
  · exact fun _ _ e => PartitionPathRenaming.agree_on_iff.2 fun n hn => PartitionPathRenaming.agree_off_iff.1 e n
      (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using PartitionPathRenaming.agree_on_sdiff_inf_off_le_off (I := I) (I' := I ∪ J)

theorem exists_move_disjoint_copies [Fintype Γ] {I J : Finset CoordSlot} (hd : Disjoint I J) {X Y : SampleDomain → Γ}
    (hX : (CoordBlock.ofFinset I).Is X) (hY : (CoordBlock.ofFinset J).Is Y) (hNondegX :
        Uniform2 X) (hNondegY : Uniform2 Y) :
    ∃ g : RenamingGroup, rename2 g Y = X ∧ (agreeOff J).move g.1 = agreeOff I := by
  have dX := dependsOn_of_copySupport_is hX
  have hYSupport := dependsOn_of_copySupport_is hY
  have ind := indep_of_disjoint_supports dX hYSupport hd
  obtain ⟨g, hgForward, hg⟩ := conj (Finset.union_comm J I ▸ pair_dependsOn_support hYSupport dX) (pair_dependsOn_support dX hYSupport)
    (same_law_pair_of_indep ind.symm ind (same_law_of_uniform hNondegY hNondegX) (same_law_of_uniform hNondegX hNondegY))
  have hXY : rename2 g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [agreeOff_eq_inf_of_disjoint hd.symm, ConfigPartition.move_inf, Finset.union_comm J I,
      hgForward.move_coordinate_relations.2, ← copySupport_is_iff_ker_eq_agreeOn.1 hX, ← ker_rename, hXY,
    copySupport_is_iff_ker_eq_agreeOn.1 hY, ← agreeOff_eq_inf_of_disjoint hd]

theorem exists_move_matching_blocks [Fintype Γ] {B B' : CoordBlock} {X Y : SampleDomain →
    Γ} (hX : B.Is X) (hY : B'.Is Y) (hNondegX : Uniform2 X)
    (hNondegY : Uniform2 Y) : ∃ g : RenamingGroup, rename2 g Y = X ∧ (B'.move g).agreeOffRel = B.agreeOffRel := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, hNondegE, hE⟩ := exists_disjoint_uniform_copy Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := exists_move_disjoint_copies hd.1 (move_inv_eq_copySupport B ▸ is_move hX B.g⁻¹) hE (hNondegX.rename2 _) hNondegE
  obtain ⟨k, hk, hkSpec⟩ := exists_move_disjoint_copies hd.2.symm hE (move_inv_eq_copySupport B' ▸ is_move hY
      B'.g⁻¹) hNondegE (hNondegY.rename2 _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [rename_mul, rename_mul, rename_mul, hk, hg, rename_rename_inv]
  · change ConfigPartition.move B.g.1 (ConfigPartition.move g.1 (ConfigPartition.move k.1 (B'.move B'.g⁻¹).agreeOffRel)) = _
    rw [move_inv_eq_copySupport]
    exact congrArg (ConfigPartition.move B.g.1) ((congrArg (ConfigPartition.move g.1) hkSpec).trans cg)

theorem agreeOn_union (I J : Finset CoordSlot) : agreeOn (I ∪ J) = agreeOn I ⊓ agreeOn J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, PartitionPathRenaming.agree_on_iff, Finset.forall_mem_union]
end Locality

theorem Indep.exists_representative_of_blocks {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') :
    ∃ B : CoordBlock, B.refinesBlock Z ∧ B.isLocalOffBlock Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, hIndexJ⟩ := Locality.exists_renaming_disjoint_support h.2.1 I
  have ind := indep_of_disjoint_supports hI hIndexJ hd
  obtain ⟨g, hg, hg'⟩ := Locality.conj_pair (ind.1.pair2 ind.2.1) (h.1.pair2 h.2.1)
    (Locality.same_law_pair_of_indep ind h (fun _ => rfl) (Locality.same_law_of_action h.2.1 k))
  have on : (CoordBlock.ofFinset I).refinesBlock Z := dependsOn_iff_kerOn.1 hI
  exact ⟨(CoordBlock.ofFinset I).move g, hg ▸ Locality.depends_on_block_move on g,
      hg' ▸ Locality.depends_off_block_move (Locality.depends_off_of_disjoint hd hIndexJ) g⟩

theorem Uniform2.exists_representative_of_blocks [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain →
    Δ} (hE : Uniform2 E) (h : Indep E Z) :
    ∃ B : CoordBlock, B.Is E ∧ B.isLocalOffBlock Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, hIndexJ⟩ := exists_disjoint_uniform_copy Γ I
  have ind := indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is hIndexJ) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := Locality.conj_pair (ind.1.pair2 ind.2.1) (h.1.pair2 h.2.1)
    (Locality.same_law_pair_of_indep ind h (Locality.same_law_of_uniform u₀ hE) fun _ => rfl)
  exact ⟨(CoordBlock.ofFinset J).move g, hg ▸ Locality.is_move hIndexJ g,
      hg' ▸ Locality.depends_off_block_move (Locality.depends_off_of_disjoint hd.symm hI) g⟩

theorem CoordBlock.exists_split_of_uniform_pair [Fintype Γ] [Fintype Δ] {B : CoordBlock}
    {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : B.Is (pair2 E E'))
    (hu : Uniform2 (pair2 E E')) : ∃ B₁ B₂, B.Split2 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, hNondegY, hY⟩ := exists_disjoint_uniform_copy Γ ∅
  obtain ⟨Y', J', hd, hNondegYPrime, hY'⟩ := exists_disjoint_uniform_copy Δ J
  have hPairLocal : (CoordBlock.ofFinset (J ∪ J')).Is (pair2 Y Y') := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn, Locality.agreeOn_union,
        ← Locality.copySupport_is_iff_ker_eq_agreeOn.1 hY, ← Locality.copySupport_is_iff_ker_eq_agreeOn.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, hAgreeOff⟩ := Locality.exists_move_matching_blocks h hPairLocal hu
    (uniform_pair_iff.2 ⟨hNondegY, hNondegYPrime, indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is hY)
        (Locality.dependsOn_of_copySupport_is hY') hd⟩)
  have e : rename2 g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : rename2 g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ Locality.is_move hPairLocal g), hAgreeOff.symm⟩,
    e ▸ Locality.is_move hY g, e' ▸ Locality.is_move hY' g⟩

theorem CoordBlock.Is.loc {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.Is Z) : Loc Z :=
  ((Locality.loc_restrict B.I).rename2 B.g).of_determined fun _ _ e => Eq.ge h e

theorem singleton_copySupport_is_coord {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (CoordBlock.ofFinset
    {digitIndex q l}).Is (coord2 q l) := by
  have lt : ∀ ω : SampleDomain, (ω (digitIndex q l) : ℕ) < q := fun ω => (ω (digitIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine Locality.copySupport_is_iff_ker_eq_agreeOn.2 (Setoid.ext fun ω ω' => ?_)
  rw [PartitionPathRenaming.agree_on_iff, Setoid.ker_def, coord2, coord2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem uniform_coord_family {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => coord2 q (i α) ω :=
  uniform_family_iff.2 ⟨fun _ => Locality.nondegenerate_of_copySupport_card (singleton_copySupport_is_coord hq _)
      ((Locality.card_singleton_coordinates hq _).trans (ZMod.card q).symm),
    Locality.joint_indep_of_disjoint_supports (fun α => Locality.dependsOn_of_copySupport_is
        (singleton_copySupport_is_coord hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem CoordBlock.exists_coordinate_realization {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : CoordBlock}
    {E : σ → SampleDomain → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : Uniform2 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : RenamingGroup, (∀ α, rename2 g (coord2 q (i α)) = E α) ∧
      (CoordBlock.mk g (Finset.univ.image fun α => digitIndex q (i α))).agreeOffRel = B.agreeOffRel := by
  have names : (CoordBlock.ofFinset (Finset.univ.image fun α => digitIndex q (i α))).Is fun ω α => coord2 q (i α) ω := by
    refine Locality.copySupport_is_iff_ker_eq_agreeOn.2 (Setoid.ext fun ω ω' => ?_)
    rw [PartitionPathRenaming.agree_on_iff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (Locality.copySupport_is_iff_ker_eq_agreeOn.1 (singleton_copySupport_is_coord hq (i α))) ω ω'
    rw [PartitionPathRenaming.agree_on_iff] at this
    simpa using this
  obtain ⟨g, hg, hAgreeOff⟩ := Locality.exists_move_matching_blocks hB names hE (uniform_coord_family hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, hAgreeOff⟩

end AuxiliaryTheory.PrimeCoordinates
