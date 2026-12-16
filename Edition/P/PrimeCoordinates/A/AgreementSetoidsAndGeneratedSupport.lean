/- Reading edition
Develops agreement setoids on index sets under differences and unions, shows renamings
move supported generated subspaces, and proves elements are approximated by finitely
generated supported ones forming closed sets.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.C.ClosedBoundedSublattices
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

private theorem setoid_sup_of_chain {r s : Setoid (Config CoordSlot)} {ω μ ω' : Config CoordSlot} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem agree_on_sdiff (A I : Finset CoordSlot) : agreeOn (A \ I) = agreeOn A ⊔ agreeOff I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (PartitionPathRenaming.agree_on_antitone Finset.sdiff_subset) PartitionPathRenaming.agree_off_le_agree_on_sdiff)
  simp only [PartitionPathRenaming.agree_on_iff, Finset.mem_sdiff] at h
  exact setoid_sup_of_chain (μ := fun n => if n ∈ I then ω n else ω' n)
    (PartitionPathRenaming.agree_on_iff.2 fun _ _ => by grind) (PartitionPathRenaming.agree_off_iff.2 fun _ _ => by grind)

theorem agree_off_sdiff (A I : Finset CoordSlot) : agreeOff (A \ I) = agreeOn I ⊓ agreeOff A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, PartitionPathRenaming.agree_on_iff, PartitionPathRenaming.agree_off_iff, Finset.mem_sdiff]; grind

theorem agreeOn_union (I J : Finset CoordSlot) : agreeOn (I ∪ J) = agreeOn I ⊓ agreeOn J :=
  Locality.agreeOn_union I J

theorem agree_off_union (I J : Finset CoordSlot) : agreeOff (I ∪ J) = agreeOff I ⊔ agreeOff J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (PartitionPathRenaming.agree_off_mono Finset.subset_union_left) (PartitionPathRenaming.agree_off_mono Finset.subset_union_right))
  simp only [PartitionPathRenaming.agree_off_iff, Finset.mem_union, not_or] at h
  exact setoid_sup_of_chain (μ := fun n => if n ∈ I then ω' n else ω n)
    (PartitionPathRenaming.agree_off_iff.2 fun _ _ => by grind) (PartitionPathRenaming.agree_off_iff.2 fun _ _ => by grind)

theorem move_agree_off_of_disjoint {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (agreeOff I).move g.1 = agreeOff I := by
  rw [Locality.agreeOff_eq_inf_of_disjoint hd, ConfigPartition.move_inf, hg.agreeOn_move.1,
    (hg.mono Finset.subset_union_right).agreeOn_move.2]

theorem smul_step (g : RenamingGroup) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem move_mem_supported_steps {g : RenamingGroup} {J J' : Finset CoordSlot} (h₁ : (agreeOn J).move g.1 = agreeOn J')
    (h₂ : (agreeOff J).move g.1 = agreeOff J') {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F J) :
    (W.act.hom g).app Unit U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.act_filtration_step g x a ⟨_, hx⟩⟩

theorem supported_steps_mono {I J : Finset CoordSlot} (h : I ⊆ J) :
    supportedSteps PartitionPath.IsFinitelyAdapted W.F I ⊆ supportedSteps PartitionPath.IsFinitelyAdapted W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, PartitionPathRenaming.mono8 hx h, e⟩

theorem move_supported_step_eq {g : RenamingGroup} {I J : Finset CoordSlot} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.act_filtration_step g x a hx, hxJ.move_eq_of_disjoint_support hg hd]

theorem IsDisjointGenerated.move {g : RenamingGroup} {I I' : Finset CoordSlot} (h₁ : (agreeOn I').move g.1 = agreeOn I)
    (h₂ : (agreeOff I').move g.1 = agreeOff I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : IsDisjointGenerated W I' S) :
    IsDisjointGenerated W I ((W.act.hom g).app ι S) := by
  refine FiniteRankModel.app_mem_generated_closure (W.hActDim g ι) (fun U hU => ?_) h
  obtain ⟨J, hIndexJ, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, hOrdZero⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).agreeOn_move
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, hIndexJ.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, move_mem_supported_steps ?_ ?_ (supported_steps_mono hJ' hU)⟩
  · rw [agree_on_sdiff, ConfigPartition.move_sup, hfB, h₂, ← agree_on_sdiff]
  · rw [agree_off_sdiff, ConfigPartition.move_inf, h₁, hOrdZero, ← agree_off_sdiff]

theorem StepsDisjointGenerated.move {g : RenamingGroup} {I I' : Finset CoordSlot} (h₁ : (agreeOn I').move g.1 = agreeOn I)
    (h₂ : (agreeOff I').move g.1 = agreeOff I) {y : W.M.F} (h : StepsDisjointGenerated W I' y) :
    StepsDisjointGenerated W I (g • y) := fun t => IsDisjointGenerated.move h₁ h₂ (h t)

theorem unit_submodule_family_top (𝒰 : Set (W.M.Sub Unit)) : IsClosedBoundedSublattice (W.M.approxClosure 𝒰 Unit) where
  top := by
    rw [← SubmoduleModel.Sub.comap_zero2 (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact FiniteRankModel.generated_mem_approxClosure (SubmoduleModel.Generated.comap 0 (SubmoduleModel.Generated.bot Unit))
  bot := FiniteRankModel.generated_mem_approxClosure (SubmoduleModel.Generated.bot Unit)
  sup := (FiniteRankModel.closed_generatedFamily 𝒰).sup
  inf := (FiniteRankModel.closed_generatedFamily 𝒰).inf
  lim := fun _ => FiniteRankModel.mem_closure_of_approx

theorem steps_disjoint_generated_closed_cone (I : Finset CoordSlot) :
    IsBoxCone {y | StepsDisjointGenerated W I y} ∧ IsClosed {y | StepsDisjointGenerated W I y} :=
  have h := unit_submodule_family_top (W := W) (disjointGenerators W I)
  ⟨⟨h.zero_step, fun c _ => h.smul_step_of_ne_zero c, fun _ hx _ => h.box_step_eq_iSup_int hx⟩, h.exceptionalSet_isClosed⟩

theorem StepsDisjointGenerated.mono {I J : Finset CoordSlot} {y : W.M.F} (h : StepsDisjointGenerated W I y)
    (hIndexJ : J ⊆ I) : StepsDisjointGenerated W J y :=
  fun t => FiniteRankModel.generated_closure_mono (𝒰 := disjointGenerators W I) (𝒰' := disjointGenerators W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left hIndexJ, hU⟩) (h t)

theorem StepsDisjointGenerated.g {I I' : Finset CoordSlot} {y : W.M.F} (h : StepsDisjointGenerated W I y) {g : RenamingGroup}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : StepsDisjointGenerated W I (g • y) := by
  refine h.move ?_ (move_agree_off_of_disjoint hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, agree_on_sdiff, ConfigPartition.move_sup,
    (hg.mono Finset.subset_union_right).agreeOn_move.1, hg.agreeOn_move.2]

theorem supported_of_steps_in_approx_closure {I : Finset CoordSlot} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.approxClosure (supportedSteps PartitionPath.IsFinitelyAdapted W.F I) Unit) : SupportedOn I y :=
  fun g _ hg hd => Filtration2.ext (funext fun t => by
    rw [smul_step]
    exact FiniteRankModel.app_eq_of_fix_generators (W.hActDim g Unit)
        (fun _ => move_supported_step_eq hg hd.symm) (h t))

theorem supported_of_adapted_path {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) : SupportedOn I (W.F x) :=
  supported_of_steps_in_approx_closure fun t => FiniteRankModel.generated_mem_approxClosure (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem exists_finite_support_generated {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubmoduleModel.Generated W.basicSubs ι S) :
    ∃ I, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, hIndexJ⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (supported_steps_mono Finset.subset_union_left hU);
        exact hIndexJ.mono fun _ hU => .gen (supported_steps_mono Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem exists_generated_close {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, SubmoduleModel.Generated W.basicSubs ι T ∧ ValuedLattice.dist2 S T < ε :=
  (show S ∈ W.M.approxClosure W.basicSubs ι by rw [EquivariantModel.IsDense.dense]; trivial) ε hε

theorem exists_finite_generated_step_approx (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset CoordSlot) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, cmFieldPropertiesProof⟩ := Metric.dense_iff.1
    (Filtration2.dense_finite_valued (𝒟 := {S | SubmoduleModel.Generated W.basicSubs Unit S}) (.gen W.top_mem_basicSubs) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => exists_generated_close a) y ε hε
  have := fin.fintype
  choose names hOmegaBound using fun S : Set.range z.step => exists_finite_support_generated (S.2.choose_spec ▸ cmFieldPropertiesProof _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (hOmegaBound ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (supported_steps_mono (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem perm_image_agree_move {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (permuteIndex τ))
    (A : Finset CoordSlot) : ConfigPartition.move (permuteSample τ) (agreeOn (A.image (permuteIndex τ))) = agreeOn A ∧
      ConfigPartition.move (permuteSample τ) (agreeOff (A.image (permuteIndex τ))) = agreeOff A := by
  have point (ω : SampleDomain) (m : CoordSlot) : permuteSample τ ω (permuteIndex τ m) = ω m := by
    simp only [permuteSample, permuteIndex, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [ConfigPartition.move, Locality.permute_sample_symm_eq_of_involutive inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, PartitionPathRenaming.agree_on_iff, PartitionPathRenaming.agree_off_iff]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem SupportedOn.agreeOff {I I' : Finset CoordSlot} {y : W.M.F} (h : SupportedOn I y) (hd : Disjoint I' I) :
    StepsDisjointGenerated W I' y := by
  refine (steps_disjoint_generated_closed_cone I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, cmFieldPropertiesProof⟩ := exists_finite_generated_step_approx y (half_pos hε)
  obtain ⟨g, I'', hDisjointUnion, ex⟩ := exists_involutive_swap_disjoint I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at hDisjointUnion
  have fix : g • y = y := h g _ (isInvolutiveSwap.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, hDisjointUnion.2.1.symm⟩)
  obtain ⟨τ, hg, inv, hTauSpec, -⟩ := ex
  obtain ⟨hInvLeft, hInvRight⟩ := perm_image_agree_move inv I'
  rw [← hg, hTauSpec] at hInvLeft hInvRight
  refine ⟨g • z, StepsDisjointGenerated.move hInvLeft hInvRight fun t => FiniteRankModel.generated_mem_approxClosure
    (SubmoduleModel.Generated.mono (𝒱 := disjointGenerators W I'') (fun _ hU => .gen ⟨J, hDisjointUnion.2.2, hU⟩) (cmFieldPropertiesProof t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end AuxiliaryTheory.PrimeCoordinates
