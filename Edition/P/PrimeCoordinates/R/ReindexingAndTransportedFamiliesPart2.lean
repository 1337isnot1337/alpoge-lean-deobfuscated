/- Reading edition
Constructs finitary permutations matching initial coordinates of embeddings, transports
vectors, forms and coordinate setoids along them, and shows base families are eventually
locally transported under every embedding.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportSystemPropertiesPart2

public import P.PrimeCoordinates.D.DiagonalCopyActionEmbeddings

import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LogCircle

open MetricCone

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def reindex2 (g : finitaryGL p) : RenamingGroup := rho2 p all g

theorem rename_tripleForm_reindex (g : finitaryGL p) (d : CoordSpace p) : rename2 (reindex2 g) (tripleForm p all d) = tripleForm p all (g.1 d) :=
  rho_apply_linear_form all hp.out.two_le g d

theorem mem_initial_span_of_supportBelow {d : CoordSpace p} (h : supportBelow p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem supportBelow_of_supported_action {g : finitaryGL p} (hg : finitaryLinearGroup.Support2 (R := ZMod p) g i) {d : CoordSpace p}
    (h : supportBelow p i d) : supportBelow p i (g.1 d) := by
  exact Admissibility.map_preserves_initial_support hg h

structure PreservesIndexedData (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem PreservesIndexedData.nonempty_of_card_le2 (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (PreservesIndexedData i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def PreservesIndexedData.coordinateFamily (c : PreservesIndexedData i u u') (p : ℕ) [Fact p.Prime] : finitaryGL p := ofFinitaryPerm c.σ c.fin

private theorem PreservesIndexedData.reindex_apply_eq_mapDomain (c : PreservesIndexedData i u u') (v : CoordSpace p) :
    (c.coordinateFamily p).1 v = Finsupp.mapDomain c.σ v := by
  simp [PreservesIndexedData.coordinateFamily, ofFinitaryPerm, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem PreservesIndexedData.induced_gl_apply_basis (c : PreservesIndexedData i u u') (n : ℕ) : (c.coordinateFamily p).1 (e p n) = e p (c.σ n) := by
  rw [c.reindex_apply_eq_mapDomain]
  exact Finsupp.mapDomain_single

theorem PreservesIndexedData.induced_gl_embedVector (c : PreservesIndexedData i u u') {d : CoordSpace p} (h : supportBelow p i d) : (c.coordinateFamily p).1
    (embedVector u d) = embedVector u' d := by
  rw [c.reindex_apply_eq_mapDomain]
  simp only [embedVector, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem embedForm_basis_apply (v : ℕ ↪ ℕ) (φ : CoordDual p) (m : ℕ) : embedForm v φ (e p (v m)) = φ (e p m) := by
  simpa [embedVector, e] using embedForm_embedVector v φ (e p m)

theorem embedForm_zero_off_initial_image {φ : CoordDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    embedForm u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [embedForm_basis_apply]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact embedForm_basis_zero_of_notMem_range φ hr

theorem PreservesIndexedData.dualAction_embedForm (c : PreservesIndexedData i u u') {φ : CoordDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    dualAction (c.coordinateFamily p) (embedForm u φ) = embedForm u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, dualAction, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.coordinateFamily p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.induced_gl_apply_basis, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show embedForm u φ (e p (c.σ.symm n)) = embedForm u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, embedForm_basis_apply, c.eq m hm, embedForm_basis_apply]
  · push Not at hr
    rw [embedForm_zero_off_initial_image h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      embedForm_zero_off_initial_image h hr]

omit hp in
theorem digitIndex_comp_injective : Function.Injective (digitIndex p) := by
  intro a b hab
  simpa [digitIndex] using congrArg Prod.snd hab

theorem agreeOn_digit_image_iff (S : Finset ℕ) (ω ω' : SampleDomain) :
    agreeOn (S.image (digitIndex p)) ω ω' ↔ ∀ l ∈ S, coord2 p l ω = coord2 p l ω' := by
  rw [PartitionPathRenaming.agree_on_iff, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => Admissibility.coord_eq_iff.symm

private theorem PreservesIndexedData.coord_reindex_symm_apply (c : PreservesIndexedData i u u') (l : ℕ) (ω : SampleDomain) :
    coord2 p l ((reindex2 (c.coordinateFamily p)).1.symm ω) = coord2 p (c.σ l) ω := by
  have hf := congrFun (rename_tripleForm_reindex (c.coordinateFamily p) (e p l)) ω
  rw [c.induced_gl_apply_basis] at hf
  simpa [rename2, e, linear_form_single_one] using hf

theorem PreservesIndexedData.agreeOn_move (c : PreservesIndexedData i u u') (S : Finset ℕ) :
    (agreeOn (S.image (digitIndex p))).move (reindex2 (c.coordinateFamily p)).1 = agreeOn ((S.image c.σ).image (digitIndex p)) := by
  ext ω ω'
  rw [PartitionPathRenaming.move_iff, agreeOn_digit_image_iff, agreeOn_digit_image_iff, Finset.forall_mem_image]
  simp only [c.coord_reindex_symm_apply (p := p)]

theorem PreservesIndexedData.isAdapted_move_zero_one (c : PreservesIndexedData i u u') (S : Finset ℕ) :
    (agreeOff (S.image (digitIndex p))).move (reindex2 (c.coordinateFamily p)).1 = agreeOff ((S.image c.σ).image (digitIndex p)) := by
  obtain ⟨N, hN⟩ := (finitaryLinearGroup.eventually_supportedOn (c.coordinateFamily p)).exists
  have hT : ∀ (ω : SampleDomain) n, (∀ l ∈ Finset.range N, digitIndex p l ≠ n) → (reindex2 (c.coordinateFamily p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := PartitionPathRenaming.agree_off_iff.1 ((rho_renaming_of_supportedOn all hp.out.two_le hN).1 ((reindex2 (c.coordinateFamily p)).1.symm ω)) n
        (by simp only [initialCoordSet, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [reindex2] using hx.symm
  ext ω ω'
  rw [PartitionPathRenaming.move_iff, PartitionPathRenaming.agree_off_iff, PartitionPathRenaming.agree_off_iff]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, digitIndex p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.coord_reindex_symm_apply (p := p) (c.σ.symm l) ω
    have e₂ := c.coord_reindex_symm_apply (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← Admissibility.coord_eq_iff, ← e₁, ← e₂, Admissibility.coord_eq_iff]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, hImageEq⟩ := Finset.mem_image.1 hm
    rwa [← digitIndex_comp_injective hImageEq]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← Admissibility.coord_eq_iff, c.coord_reindex_symm_apply (p := p), c.coord_reindex_symm_apply (p := p), Admissibility.coord_eq_iff]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (digitIndex_comp_injective hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem PreservesIndexedData.move (c : PreservesIndexedData i u u') : (agreeOn (initialCoordSet p u i)).move (reindex2 (c.coordinateFamily p)).1 = agreeOn
    (initialCoordSet p u' i) ∧
    (agreeOff (initialCoordSet p u i)).move (reindex2 (c.coordinateFamily p)).1 = agreeOff (initialCoordSet p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, initialCoordSet p v i = ((Finset.range i).image v).image (digitIndex p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.agreeOn_move (p := p) _, c.isAdapted_move_zero_one (p := p) _⟩

omit hp in
theorem disjoint_initialCoordSet_of_avoids (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (initialCoordSet p u i)
    (initialCoordSet p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', digitIndex_comp_injective he⟩

theorem nondegenerate_component7 (ι : ℕ ↪ ℕ) {d : CoordSpace p} (hd : d ≠ 0) : Uniform2 (tripleForm p ι d) := by
  exact Admissibility.nondegenerate_component7 hd

theorem initialHyperplaneForms_dependsOn (ι : ℕ ↪ ℕ) (φ : CoordDual p) : DependsOn (initialHyperplaneForms ι i φ)
    (initialCoordSet p ι i : Set CoordSlot) := by
  intro ω ω' hw
  funext d
  show tripleForm p ι d.1 ω = tripleForm p ι d.1 ω'
  refine Admissibility.triple_form_eq_of_agree fun l hl => ?_
  rw [Admissibility.coord_eq_iff]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem agreeOn_inf_agreeOff2 (I : Finset CoordSlot) : agreeOn I ⊓ agreeOff I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, PartitionPathRenaming.agree_on_iff, PartitionPathRenaming.agree_off_iff] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem inf_agreeOff_sup_agreeOn {Y : ConfigPartition CoordSlot} {I : Finset CoordSlot}
    (hY : ConfigPartition.DependsOnlyOn Y I) : Y ⊓ agreeOff I ⊔ agreeOn I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let patchedOmega : Config CoordSlot := fun n => if n ∈ I then ω' n else ω n
  have h₁ : agreeOn I patchedOmega ω' := PartitionPathRenaming.agree_on_iff.2 fun n hn => by simp [patchedOmega, hn]
  have h₃ : (Y ⊓ agreeOff I) ω patchedOmega := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), PartitionPathRenaming.agree_off_iff.2 fun n hn => by simp [patchedOmega, hn]⟩
  exact (Y ⊓ agreeOff I ⊔ agreeOn I).iseqv.trans (le_sup_left (b := agreeOn I) h₃)
      (le_sup_right (a := Y ⊓ agreeOff I) h₁)

private theorem lift_negStep_eq_F {Y : ConfigPartition CoordSlot} {I : Finset CoordSlot} (hY : ConfigPartition.DependsOnlyOn Y I) :
    PartitionPath.lift ((1 : NNReal) : ℝ) I (PartitionPath.negStep Y I) = PartitionPath.F Y := by
  funext t
  simp only [PartitionPath.lift, PartitionPath.joinAt, PartitionPath.negStep, PartitionPath.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, agreeOn_inf_agreeOff2]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, inf_agreeOff_sup_agreeOn hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem map_negStep_eq_box_indexElement {K : Type} [Field K] {W : EquivariantModel K} {Y : ConfigPartition CoordSlot} {I : Finset CoordSlot} (h : Y.DependsOnlyOn I) :
    W.F (.negStep Y I) = W.F (.F Y) ⊞₂ indexElement W I := by
  have hx := PartitionPath.supported_negative_step h
  have hl := W.lift 1 I _ hx
  rw [lift_negStep_eq_F h, one_smul] at hl
  have hk : Filtration2.CancelsOnSteps (partitionValue W (restrictTo I)) (indexElement W I) (W.F (PartitionPath.negStep Y I)) := fun a =>
    cellSplit_of_supported_approxClosure (FiniteRankModel.generated_mem_approxClosure (SubmoduleModel.Generated.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, MetricCone.box_comm (W.F (PartitionPath.F (agreeOn I)))]
  exact ((partition_index_opposite I).box_opposite_cancel hk).symm

variable {W : ResidueClosureModel p} (D : WeightedSupportSystem W)

theorem F_one_of_ne_zero {d : CoordSpace p} (hd : d ≠ 0) : (D.B all).F 1 d = partitionValue W (tripleForm p all d) := by
  rw [D.link all 1 d Admissibility.is_admissible_weight_one hd, D.one _ (Admissibility.nondegenerate_component7 hd)]

theorem reindex_smul_F_one (g : finitaryGL p) {d : CoordSpace p} (hd : d ≠ 0) : reindex2 g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [F_one_of_ne_zero D hd, F_one_of_ne_zero D hgd, smul_partitionElement _ (Admissibility.triple_form_loc d), rename_tripleForm_reindex]

private theorem supportBelow_symm_apply {g : finitaryGL p} (hg : finitaryLinearGroup.Support2 (R := ZMod p) g i) {d : CoordSpace p} (hd : supportBelow p i d) :
    supportBelow p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : CoordSpace p, v ∈ M ↔ supportBelow p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v hVMem => (hM _).2 (supportBelow_of_supported_action hg ((hM v).1 hVMem))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem reindex_smul_H_one (g : finitaryGL p) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    reindex2 g • (D.B all).H 1 φ = (D.B all).H 1 (dualAction g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (finitaryLinearGroup.eventually_supportedOn g))
  have hg : finitaryLinearGroup.Support2 g i := (hi i le_rfl).2
  have hPhiInj2 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have hDualActionEval : ∀ v, dualAction g φ v = φ (g.1.symm v) := fun _ => rfl
  have hDualActionVanishes : ∀ l, i ≤ l → dualAction g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [hDualActionEval, he]; exact hPhiInj2 l hl
  have hTripleFormEquivariant : ∀ (ω : SampleDomain) (d : CoordSpace p), tripleForm p all d ((reindex2 g).1.symm ω) = tripleForm p all (g.1 d) ω :=
    fun ω d => congrFun (rename_tripleForm_reindex g d) ω
  rw [D.hyperplane_eq all φ i hPhiInj2 hφ.1, D.hyperplane_eq all (dualAction g φ) i hDualActionVanishes (hφ.dualAction g).1, smul_box2,
    Admissibility.renaming_smul_index_element (g := reindex2 g) (rho_renaming_of_supportedOn all hp.out.two_le hg), smul_partitionElement _
        ⟨_, initialHyperplaneForms_dependsOn all φ⟩]
  congr 1
  refine partitionElement_eq_of_refines (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : supportBelow p i (g.1 d) ∧ dualAction g φ (g.1 d) = 0 :=
      ⟨supportBelow_of_supported_action hg d.2.1, by rw [hDualActionEval, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show tripleForm p _ d.1 _ = tripleForm p _ d.1 _
    rw [hTripleFormEquivariant, hTripleFormEquivariant]
    exact congrFun hw ⟨_, hd⟩
  · have hd : supportBelow p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨supportBelow_symm_apply hg d.2.1, by rw [← hDualActionEval]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [rename2, Function.comp_apply, initialHyperplaneForms, hTripleFormEquivariant, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure LocallyTransportedFamily (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  scaledPartitionFamily : ∃ x : PartitionPath CoordSlot, x.AdaptedTo (initialCoordSet p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : PreservesIndexedData i u u'), reindex2 (c.coordinateFamily p) • y u = y u'

theorem LocallyTransportedFamily.exists_adapted_representative {y : (ℕ ↪ ℕ) → W.M.F} (h : LocallyTransportedFamily i y) (u : ℕ ↪ ℕ) :
    ∃ x : PartitionPath CoordSlot, x.AdaptedTo (initialCoordSet p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.scaledPartitionFamily
  obtain ⟨c⟩ := PreservesIndexedData.nonempty_of_card_le2 i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨PartitionPath.move (reindex2 (c.coordinateFamily p)).1 x, hx.move hf ho, ?_⟩
  rw [← smul_F_of_adapted _ ⟨_, hx⟩, hxy, h.carry]

theorem eventually_locally_transported_F {d : CoordSpace p} (hd : d ≠ 0) : ∀ᶠ i in atTop, LocallyTransportedFamily i fun u => (D.B all).F 1
    (embedVector u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : supportBelow p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have hMappedDNeZero : ∀ u : ℕ ↪ ℕ, embedVector u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨PartitionPath.F (Setoid.ker (tripleForm p all d)), PartitionPath.supported_F fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact Admissibility.triple_form_eq_of_agree fun l hl =>
      Admissibility.coord_eq_iff.2 (PartitionPathRenaming.agree_on_iff.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show embedVector all d = d from Finsupp.mapDomain_id, F_one_of_ne_zero D hd]; rfl
  · rw [reindex_smul_F_one D _ (hMappedDNeZero u), c.induced_gl_embedVector hdi]

theorem eventually_locally_transported_H {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∀ᶠ i in atTop, LocallyTransportedFamily i fun u =>
    (D.B all).H 1 (embedForm u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have hPhiInj2 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have hKerCompatible : ConfigPartition.DependsOnlyOn (Setoid.ker (initialHyperplaneForms all i φ)) (initialCoordSet p all i) :=
    fun ω ω' hw => initialHyperplaneForms_dependsOn all φ fun n hn => PartitionPathRenaming.agree_on_iff.1 hw n hn
  have hPhiFixed : embedForm all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact embedForm_basis_apply all φ n
  refine ⟨⟨PartitionPath.negStep (Setoid.ker (initialHyperplaneForms all i φ)) (initialCoordSet p all i), PartitionPath.supported_negative_step hKerCompatible, ?_⟩,
      fun u u' c => ?_⟩
  · rw [hPhiFixed, D.hyperplane_eq all φ i hPhiInj2 hφ.1]
    exact map_negStep_eq_box_indexElement hKerCompatible
  · rw [reindex_smul_H_one D _ (hφ.embedForm u), c.dualAction_embedForm hPhiInj2]

end AuxiliaryTheory.PrimeCoordinates.LogCircle
