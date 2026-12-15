/- Reading edition
Uses finitary permutations to transport embedded vectors, forms and coordinate relations,
establishing eventual local representations for the associated unit-weight filtration
families.
-/

module

public import P.PrimeCoordinates.E.EquivariantWeightedSupportSystems
public import P.PrimeCoordinates.D.DiagonalActionsOnDisjointCoordinates
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
open MetricCone
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def reindex2 (g : finitaryGL p) : RenamingGroup := rho2 p all g
theorem rename_tripleForm_reindex (g : finitaryGL p) (d : CoordSpace p) : rename2 (reindex2 g) (tripleForm p all d) = tripleForm p all (g.1 d) :=
  rho_apply_linear_form all hp.out.two_le g d

theorem mem_initial_span_of_supportBelow {d : CoordSpace p} (h : supportBelow p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem supportBelow_of_supported_action {g : finitaryGL p} (hg : finitaryLinearGroup.Support2 (R := ZMod p) g i) {d : CoordSpace p} (h : supportBelow p i d) : supportBelow p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (mem_initial_span_of_supportBelow h)

structure MapsIntegerSteps (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem MapsIntegerSteps.nonempty_of_card_le2 (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (MapsIntegerSteps i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (eventually_swap_eq_self2 (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def MapsIntegerSteps.exists_gl_conj_of_reindex (c : MapsIntegerSteps i u u') (p : ℕ) [Fact p.Prime] : finitaryGL p := ofFinitaryPerm c.σ c.fin
theorem MapsIntegerSteps.induced_gl_apply_basis (c : MapsIntegerSteps i u u') (n : ℕ) : (c.exists_gl_conj_of_reindex p).1 (e p n) = e p (c.σ n) := ofFinitaryPerm_e _ _ n
theorem MapsIntegerSteps.induced_gl_embedVector (c : MapsIntegerSteps i u u') {d : CoordSpace p} (h : supportBelow p i d) : (c.exists_gl_conj_of_reindex p).1 (embedVector u d) = embedVector u' d :=
  LinearMap.eqOn_span' (f := (c.exists_gl_conj_of_reindex p).1.toLinearMap ∘ₗ embedVector u) (g := embedVector u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.induced_gl_apply_basis, c.eq m hm]) (mem_initial_span_of_supportBelow h)
theorem embedForm_zero_off_initial_image {φ : CoordDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    embedForm u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← embedVector_e, embedForm_embedVector, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact embedForm_basis_zero_of_notMem_range φ h'
theorem MapsIntegerSteps.dualAction_embedForm (c : MapsIntegerSteps i u u') {φ : CoordDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    dualAction (c.exists_gl_conj_of_reindex p) (embedForm u φ) = embedForm u' φ := linearMap_ext_basis fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : dualAction (c.exists_gl_conj_of_reindex p) (embedForm u φ) (e p (c.σ n)) = embedForm u φ (e p n) := by simp [← c.induced_gl_apply_basis]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← embedVector_e, ← embedVector_e, embedForm_embedVector, embedForm_embedVector]
  · rw [embedForm_zero_off_initial_image h (by simpa using hn), embedForm_zero_off_initial_image h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem digitIndex_comp_injective : Function.Injective (digitIndex p) := fun _ _ e => congrArg Prod.snd e
theorem agreeOn_digit_image_iff (S : Finset ℕ) (ω ω' : SampleDomain) :
    agreeOn (S.image (digitIndex p)) ω ω' ↔ ∀ l ∈ S, coord2 p l ω = coord2 p l ω' := by
  rw [PartitionPathRenaming.agree_on_iff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (coord2 p l) = agreeOn {digitIndex p l} := singleton_copySupport_is_coord hp.out.two_le l
  rw [← Setoid.ker_def, this, PartitionPathRenaming.agree_on_iff]
  simp
theorem MapsIntegerSteps.move_coordinate_relations (c : MapsIntegerSteps i u u') (S : Finset ℕ) :
    (agreeOn (S.image (digitIndex p))).move (reindex2 (c.exists_gl_conj_of_reindex p)).1 = agreeOn ((S.image c.σ).image (digitIndex p)) := by
  have coord : ∀ l ω, coord2 p l ((reindex2 (c.exists_gl_conj_of_reindex p)).1.symm ω) = coord2 p (c.σ l) ω := fun l ω => by
    have := congrFun (rename_tripleForm_reindex (c.exists_gl_conj_of_reindex p) (e p l)) ω
    rwa [c.induced_gl_apply_basis, e, e, linear_form_single_one, linear_form_single_one] at this
  ext ω ω'
  simp only [PartitionPathRenaming.move_iff, agreeOn_digit_image_iff, Finset.forall_mem_image, coord]
theorem MapsIntegerSteps.move_agreeOff_digit_image (c : MapsIntegerSteps i u u') (S : Finset ℕ) :
    (agreeOff (S.image (digitIndex p))).move (reindex2 (c.exists_gl_conj_of_reindex p)).1 = agreeOff ((S.image c.σ).image (digitIndex p)) := by
  obtain ⟨n, hn, hS⟩ := ((finitaryLinearGroup.eventually_supportedOn (R := ZMod p) (c.exists_gl_conj_of_reindex p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have reindex2 : Renaming (reindex2 (c.exists_gl_conj_of_reindex p)).1 ((Finset.range n).image (digitIndex p)) := rho_renaming_of_supportedOn all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.induced_gl_apply_basis] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, agreeOff (S.image (digitIndex p)) =
      agreeOn ((Finset.range n \ S).image (digitIndex p)) ⊓ agreeOff ((Finset.range n).image (digitIndex p)) := fun S hS => by
    rw [← agree_off_sdiff, ← Finset.image_sdiff _ _ digitIndex_comp_injective, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), CoordIndex.move_inf, reindex2.move_coordinate_relations.2, c.move_coordinate_relations,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem MapsIntegerSteps.move (c : MapsIntegerSteps i u u') : (agreeOn (initialCoordSet p u i)).move (reindex2 (c.exists_gl_conj_of_reindex p)).1 = agreeOn (initialCoordSet p u' i) ∧
    (agreeOff (initialCoordSet p u i)).move (reindex2 (c.exists_gl_conj_of_reindex p)).1 = agreeOff (initialCoordSet p u' i) := by
  have commutant_bound_of_pow_sub : ∀ u : ℕ ↪ ℕ, initialCoordSet p u i = ((Finset.range i).image u).image (digitIndex p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [commutant_bound_of_pow_sub, commutant_bound_of_pow_sub, ← this]
  exact ⟨c.move_coordinate_relations _, c.move_agreeOff_digit_image _⟩
omit hp in
theorem disjoint_initialCoordSet_of_avoids (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (initialCoordSet p u i) (initialCoordSet p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', digitIndex_comp_injective e⟩

theorem nondegenerate_linear_form (ι : ℕ ↪ ℕ) {d : CoordSpace p} (hd : d ≠ 0) : Uniform2 (tripleForm p ι d) :=
  (nondegenerate_of_linearIndependent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (uniform_fibers_equiv (Equiv.funUnique Unit _))
theorem initialHyperplaneForms_dependsOn (ι : ℕ ↪ ℕ) (φ : CoordDual p) : DependsOn (initialHyperplaneForms ι i φ) (initialCoordSet p ι i : Set CoordSlot) :=
  fun _ _ h => funext fun d => linear_form_dependsOn_initial ι d.2.1 h

theorem map_negStep_eq_box_indexElement {K : Type} [Field K] {W : EquivariantModel K} {Y : CoordIndex CoordSlot} {I : Finset CoordSlot} (h : Y.On2 I) :
    W.F (.negStep Y I) = W.F (.F Y) ⊞₂ indexElement W I := by
  have on := PartitionPath.supported_negative_step h
  have lift : (PartitionPath.negStep Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [PartitionPath.lift, PartitionPath.joinAt, PartitionPath.negStep, PartitionPath.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [PartitionPathRenaming.agree_on_iff.1 e.1 n hn, PartitionPathRenaming.agree_off_iff.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have controlled_approx_of_same_point : agreeOn I a fun n => if n ∈ I then a n else b n := PartitionPathRenaming.agree_on_iff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ agreeOff I ⊔ agreeOn I).trans' (le_sup_right (a := Y ⊓ agreeOff I) controlled_approx_of_same_point) (le_sup_left (b := agreeOn I)
        ⟨Y.trans' (Y.symm' (h controlled_approx_of_same_point)) e, PartitionPathRenaming.agree_off_iff.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have eval_pairing_cancels := W.embed_add_relation on (PartitionPath.supported_zero (I := ∅)) (Finset.disjoint_empty_right I)
  rw [PartitionPath.add_zero2, (W.embed_negPair I).compatible_iff_inner_add_eq_zero] at eval_pairing_cancels
  rw [← lift, W.lift 1 I _ on, one_smul, box_comm (W.F (.F _))]
  exact (Orthogonal2.field_point_ext_of_base_change (W.embed_negPair I) eval_pairing_cancels).symm

variable {W : ResidueClosureModel p} (D : WeightedSupportSystem W)
theorem F_one_eq {d : CoordSpace p} (hd : d ≠ 0) : (D.B all).F 1 d = partitionValue W (tripleForm p all d) :=
  (D.link all 1 d (isAdmissibleWeight.const 1) hd).trans (D.one _ (nondegenerate_linear_form all hd))
theorem reindex_smul_F_one (g : finitaryGL p) {d : CoordSpace p} (hd : d ≠ 0) : reindex2 g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [F_one_eq D hd, F_one_eq D (by simpa using hd), smul_partitionElement _ (nondegenerate_linear_form all hd).1, rename_tripleForm_reindex]
theorem reindex_smul_H_one (g : finitaryGL p) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    reindex2 g • (D.B all).H 1 φ = (D.B all).H 1 (dualAction g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((finitaryLinearGroup.eventually_supportedOn (R := ZMod p) g).and (finitaryLinearGroup.eventually_supportedOn (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.dualAction g).2))).exists
  have reindex2 : Renaming (reindex2 g).1 (initialCoordSet p all n) := rho_renaming_of_supportedOn all hp.out.two_le hg
  have neg : NormalizedScaling.reindex2 g • indexElement W (initialCoordSet p all n) = indexElement W (initialCoordSet p all n) :=
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨_, _⟩) (B' := .copySupport _) reindex2.move_coordinate_relations.2).trans (one_smul _ _)
  have val : ∀ ω d, rename2 (NormalizedScaling.reindex2 g) (initialHyperplaneForms all n φ) ω d = tripleForm p all (g.1 d) ω := fun ω d =>
    congrFun (rename_tripleForm_reindex g d) ω
  rw [D.nonzeroOfVanishAbove all φ n h₁ hφ.1, D.nonzeroOfVanishAbove all _ n h₂ (hφ.dualAction g).1, smul_box2, neg, smul_partitionElement _ ⟨_, initialHyperplaneForms_dependsOn all φ⟩]
  refine congrArg (· ⊞₂ _) (partitionElement_eq_of_refines (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, supportBelow_of_supported_action hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, supportBelow_of_supported_action hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure LocallyTransportedFamily (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  eventually_local : ∃ x : PartitionPath CoordSlot, x.Adapted2 (initialCoordSet p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : MapsIntegerSteps i u u'), reindex2 (c.exists_gl_conj_of_reindex p) • y u = y u'
theorem LocallyTransportedFamily.exists_adapted_representative {y : (ℕ ↪ ℕ) → W.M.F} (h : LocallyTransportedFamily i y) (u : ℕ ↪ ℕ) :
    ∃ x : PartitionPath CoordSlot, x.Adapted2 (initialCoordSet p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.eventually_local
  obtain ⟨c⟩ := MapsIntegerSteps.nonempty_of_card_le2 i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← smul_F_of_adapted _ ⟨_, on⟩, hx, h.carry]⟩

theorem eventually_locally_transported_F {d : CoordSpace p} (hd : d ≠ 0) : ∀ᶠ i in atTop, LocallyTransportedFamily i fun u => (D.B all).F 1 (embedVector u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, PartitionPath.supported_F (dependsOn_iff_kerOn.1 (linear_form_dependsOn_initial all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show embedVector all d = d from Finsupp.mapDomain_id, F_one_eq D hd, partitionValue]
  · rw [reindex_smul_F_one D _ (embedVector_ne_zero hd), c.induced_gl_embedVector hi]
theorem eventually_locally_transported_H {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∀ᶠ i in atTop, LocallyTransportedFamily i fun u => (D.B all).H 1 (embedForm u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, PartitionPath.supported_negative_step (dependsOn_iff_kerOn.1 (initialHyperplaneForms_dependsOn all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : embedForm all φ = φ := linearMap_ext_basis fun n => (congrArg _ (embedVector_e all n).symm).trans (embedForm_embedVector all φ _)
    rw [this, D.nonzeroOfVanishAbove all φ i hi hφ.1, map_negStep_eq_box_indexElement (dependsOn_iff_kerOn.1 (initialHyperplaneForms_dependsOn all φ)), partitionValue]
  · rw [reindex_smul_H_one D _ (hφ.embedForm u), c.dualAction_embedForm hi]

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
