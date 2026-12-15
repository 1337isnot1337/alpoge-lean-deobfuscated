/- Reading edition
Relates projections, structure maps, and centers of lifted boundary resolutions and bounds
restricted boundary support by the ambient boundary support excluding the selected
component.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.I.IdentityBlowupBoundaryLiftCompatibility
import R.AdditionalResults.P.PushforwardBoundaryStageKernels
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem to_marked_sequence_proj_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : BlowupSequenceData X) (h : d.MarkedAdmissible p I m E) (n : ℕ) :
    ((d.toMarked p I m E h).toPrincipalization2).structureMap2 n = d.proj n :=
  BlowupSequenceData.toBlowupSequence_proj d n

private theorem pushforward_stage_embedding_proj {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    pushforwardStageEmbedding ι d hres hno hCenterEq4 n ≫ (pushforwardBlowupSequence ι d hres hno hCenterEq4).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (pushforwardBlowupSequence ι d hres hno hCenterEq4).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (pushforward_blowup_sequence_iso_zero ι d hres hno hCenterEq4)
    rw [BlowupSequenceData.proj_zero3, BlowupSequenceData.proj_zero3, pushforward_stage_embedding_zero, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [BlowupSequenceData.proj_succ, BlowupSequenceData.proj_succ, ← Category.assoc,
      pushforward_stage_embedding_commutes ι d hres hno hCenterEq4 m, Category.assoc, ih, ← Category.assoc]

theorem boundary_stage_map_proj
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t =
      (MarkedBlowupSequenceData.ofMarkedSequence s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := pushforward_stage_embedding_proj (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t
  have hconv : (MarkedBlowupSequenceData.ofMarkedSequence s).proj t
      = (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.proj t :=
    MarkedBlowupSequenceData.proj_eq_toBlowupSequenceData_proj (MarkedBlowupSequenceData.ofMarkedSequence s) t
  rw [hconv]
  exact h

theorem stage_structure_map_lift_of_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    MarkedBlowupSequence.stageStructureMap s t =
      boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t ≫
        MarkedBlowupSequence.stageStructureMap (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible) t := by
  have hStageProp3 := boundary_stage_map_proj hres hno T j hj
    (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t
  rw [MarkedBlowupSequenceData.ofMarkedSequence_proj] at hStageProp3
  have hB : (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).structureMap2 t =
      (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).proj t :=
    to_marked_sequence_proj_eq _ hMarkedAdmissible t
  have hStructEq2 : MarkedBlowupSequence.stageStructureMap (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible) t =
      (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).proj t ≫ T.structureMap2 := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact congrArg (fun f => f ≫ T.structureMap2) hB
  have e1 : boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t ≫
        ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).proj t ≫ T.structureMap2)
      = (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).proj t) ≫
            T.structureMap2 := (Category.assoc _ _ _).symm
  have e2 : (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).proj t) ≫ T.structureMap2
      = (s.structureMap2 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2 :=
    congrArg (fun f => f ≫ T.structureMap2) hStageProp3
  have stalkEquiv : (s.structureMap2 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2
      = s.structureMap2 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    Category.assoc _ _ _
  rw [hStructEq2, MarkedBlowupSequence.stageStructureMap_eq]
  exact ((e1.trans e2).trans stalkEquiv).symm

theorem stage_structure_map_lift_of_non_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    MarkedBlowupSequence.stageStructureMap s t =
      boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
        MarkedBlowupSequence.stageStructureMap (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) (t + 1) := by
  have hStageProp3 := boundary_stage_map_proj hres hno T j hj
    (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t
  rw [MarkedBlowupSequenceData.ofMarkedSequence_proj] at hStageProp3
  have hA : (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).structureMap2 (t + 1) =
      (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr)).proj (t + 1) :=
    to_marked_sequence_proj_eq _ hMarkedAdmissible (t + 1)
  have hB : (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).structureMap2 (t + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t :=
    hA.trans (BlowupSequenceData.prepend_identity_proj_succ (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr) t)
  have hStructEq2 : MarkedBlowupSequence.stageStructureMap (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) (t + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t ≫
        T.structureMap2 := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact congrArg (fun f => f ≫ T.structureMap2) hB
  have e1 : boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
        ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t ≫
          T.structureMap2)
      = (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t) ≫
            T.structureMap2 := (Category.assoc _ _ _).symm
  have e2 : (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t) ≫
            T.structureMap2
      = (s.structureMap2 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2 :=
    congrArg (fun f => f ≫ T.structureMap2) hStageProp3
  have stalkEquiv : (s.structureMap2 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2
      = s.structureMap2 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    Category.assoc _ _ _
  rw [hStructEq2, MarkedBlowupSequence.stageStructureMap_eq]
  exact ((e1.trans e2).trans stalkEquiv).symm

private def listSupportExcept {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem support_subset_list_support_except {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ listSupportExcept L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem exists_index_of_mem_support_except {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ listSupportExcept L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem is_closed_iunion_prop {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem is_closed_list_support_except {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (listSupportExcept L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact is_closed_iunion_prop ((L.get i).support).2

private theorem base_apply_eq_of_comp_eq {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem mem_stage_boundary_support_iff {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E) (t : ℕ) (x : ↥(s.obj2 t)) :
    x ∈ MarkedBlowupSequence.boundarySupport s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.obj2 t))) := by
  constructor
  · intro hx
    unfold MarkedBlowupSequence.boundarySupport at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold MarkedBlowupSequence.boundarySupport
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem boundary_support_except_eq_list {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequence p I m E) (j t : ℕ) :
    MarkedBlowupSequence.boundarySupportExcept S j t = listSupportExcept (S.boundary t) j := rfl

private theorem support_subset_except_append_left {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ listSupportExcept (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := support_subset_list_support_except (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem support_subset_except_append_singleton {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ listSupportExcept (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := support_subset_list_support_except (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem lift_boundary_iso_zero_eq_refl (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  pushforward_blowup_sequence_iso_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr

private theorem boundary_stage_map_zero_iso (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0 ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := boundary_stage_map_proj hres hno T j hj I₀ E₀ s hpr 0
  rw [MarkedBlowupSequenceData.ofMarkedSequence_proj, MarkedBlowupSequence.stage_map_zero,
    BlowupSequenceData.proj_zero3] at h
  exact h

private theorem lifted_center_comap_stage_map (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := boundaryStageMapClosedImmersion hres hno T j hj I₀ E₀ s hpr t
  rw [lift_boundary_center_eq_pushforward]
  exact comap_scheme_image_ideal (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem preimage_lifted_center_support (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.obj2 t))) := by
  ext x
  have h : x ∈ (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.mem_support_comap_iff ..
  rw [lifted_center_comap_stage_map] at h
  exact h.symm

private theorem boundary_subscheme_is_noetherian (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact noetherian_of_finite_type (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem boundary_stage_is_noetherian (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.obj2 i) :=
  @noetherian_model_over _ s.toBlowupSequence2 (boundary_subscheme_is_noetherian T j hj) i hi

private theorem boundary_support_subset_lift_preimage (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hIndexLt7 : j < E₀.length) :
    ∀ t, t ≤ s.length →
      MarkedBlowupSequence.boundarySupport s t ⊆
        ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (mem_stage_boundary_support_iff s 0 x).1 hx
      rw [MarkedBlowupSequence.boundary_zero] at hD
      obtain ⟨D₀, hDMem3, rfl⟩ := List.mem_map.1 hD
      have hDivMemMap : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := hDMem3
      obtain ⟨D₁, hDivMemTake, rfl⟩ := List.mem_map.1 hDivMemMap
      have hDivMemErase : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take hDivMemTake
      obtain ⟨i, hi, hij, hGetElemEq⟩ := List.mem_eraseIdx_iff_getElem.1 hDivMemErase
      subst hGetElemEq
      have hlen0 : i < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0).length := by
        rw [BlowupSequenceData.boundaryList_length]
        omega
      have hBoundaryGet : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [BlowupSequenceData.boundaryList_zero]
      have hxMemComap : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have hxMemSuppComap := Scheme.IdealSheafData.mem_support_comap_iff.mp hxMemComap
      have hxMemSupp := Scheme.IdealSheafData.mem_support_comap_iff.mp hxMemSuppComap
      have hStageMapZero := base_apply_eq_of_comp_eq (boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0)
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (boundary_stage_map_zero_iso hres hno T j hj I₀ E₀ s hpr) x
      have hIsoZeroHom : ⇑(liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [hStageMapZero]
        exact hxMemSupp
      show ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0) x ∈
        listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0) j
      refine support_subset_list_support_except _ j i hlen0 hij ?_
      rw [hBoundaryGet]
      exact Scheme.IdealSheafData.mem_support_comap_iff.mpr hIsoZeroHom
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.obj2 (n + 1)) :=
        boundary_stage_is_noetherian T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have hLiftMapComm : ∀ y : ↥(s.obj2 (n + 1)),
          ⇑((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr n) (⇑(s.stepMap2 n) y) := by
        intro y
        exact base_apply_eq_of_comp_eq _ _ _ _
          (boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr n) y
      have hStepCompat := preimage_lifted_center_support hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (mem_stage_boundary_support_iff s (n + 1) x).1 hx
      rw [MarkedBlowupSequence.boundaryStep s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, hDMem3, rfl⟩ := List.mem_map.1 hD'
        have hClosedPreimage : IsClosed (⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (n + 1)) j) :=
          (is_closed_list_support_except _ _).preimage
            (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [strict_support_eq_closure_diff (s.stepMap2 n) (s.center n) D₀] at hxD
        refine hClosedPreimage.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.stepMap2 n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap_iff ..).1 hy.1
        have hy2 : ⇑(s.stepMap2 n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.mem_support_comap_iff ..).2 hcon)
        have hIhn := ihn ((mem_stage_boundary_support_iff s n _).2 ⟨D₀, hDMem3, hy1⟩)
        have hStageMapStep2 : ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr n) (⇑(s.stepMap2 n) y)
            ∈ listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n) j := hIhn
        obtain ⟨i, hi, hij, hmem⟩ :=
          exists_index_of_mem_support_except ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n) j hStageMapStep2
        have hStageMapStep : ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr n) (⇑(s.stepMap2 n) y)
            ∉ ((((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 hStepCompat (⇑(s.stepMap2 n) y)).1 hcon)
        have hStageMapMem : ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
                ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n)
                (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n)[i]'hi)).support : Set _) := by
          rw [strict_support_eq_closure_diff]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.mem_support_comap_iff ..).2 ?_
            rw [hLiftMapComm y]
            exact hmem
          · intro hcon
            have hMemSuppComap := (Scheme.IdealSheafData.mem_support_comap_iff ..).1 hcon
            rw [hLiftMapComm y] at hMemSuppComap
            exact hStageMapStep hMemSuppComap
        have hlen : i < (List.map
            (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n))
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
                ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n))
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n))[i]'hlen
            = strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
                ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n)
                (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n)[i]'hi) := by
          simp
        have hfin := support_subset_except_append_left
          (List.map (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n))
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n))
          [exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (n + 1)) j
        rw [BlowupSequenceData.boundaryList_succ]
        exact hfin hStageMapMem
      · have hDEqExceptional : D = exceptionalIdeal (s.stepMap2 n) (s.center n) := by
          simpa using hD'
        subst hDEqExceptional
        rw [exceptional_ideal_eq_comap] at hxD
        have hxMemCenterSupp : ⇑(s.stepMap2 n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap_iff ..).1 hxD
        have hjLtMapLen : j < (List.map
            (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n))
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ n)).length := by
          rw [List.length_map, BlowupSequenceData.boundaryList_length]
          omega
        have hmem : ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map n)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [exceptional_ideal_eq_comap]
          refine (Scheme.IdealSheafData.mem_support_comap_iff ..).2 ?_
          rw [hLiftMapComm x]
          exact (Set.ext_iff.1 hStepCompat (⇑(s.stepMap2 n) x)).2 hxMemCenterSupp
        show ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          listSupportExcept ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (n + 1)) j
        rw [BlowupSequenceData.boundaryList_succ]
        exact support_subset_except_append_singleton _ _ j hjLtMapLen hmem

private theorem lift_of_top_boundary_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).boundary t =
      (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).boundaryList2 T.boundary t :=
  BlowupSequenceData.toMarked_boundary _ _ _ _ _ hMarkedAdmissible t

private theorem lift_of_non_top_boundary_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary t =
      (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr)).boundaryList2 T.boundary t :=
  BlowupSequenceData.toMarked_boundary _ _ _ _ _ hMarkedAdmissible t

private theorem prepend_identity_boundary_list_succ2 (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr)).boundaryList2 T.boundary (t + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
        (identityBlowupBoundary T j hj) s hpr).boundaryList2 (identityBlowupBoundary T j hj) t := by
  induction t with
  | zero =>
      rw [prepend_identity_boundary_list_one, BlowupSequenceData.boundaryList_zero]
  | succ m ih =>
      rw [BlowupSequenceData.boundaryList_succ, ih, BlowupSequenceData.boundaryList_succ, BlowupSequenceData.prependIdentityBlowup_map_succ,
        BlowupSequenceData.prependIdentityBlowup_center_succ]
      rfl

theorem boundary_support_subset_of_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    MarkedBlowupSequence.boundarySupport s t ⊆
      ⇑(boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t) ⁻¹'
        MarkedBlowupSequence.boundarySupportExcept (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible) j t := by
  have hIdPullbackEq : identityPullbackBoundary T = T.boundary := by simp [identity_pullback_boundary_eq]
  have hIndexLt7 : j < (identityPullbackBoundary T).length := by
    rw [hIdPullbackEq]
    exact hj
  have hStageEq3 := boundary_support_subset_lift_preimage hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T)
    s hpr hIndexLt7 t (le_of_lt ht)
  have h1 : (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).boundary t =
      (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).boundaryList2
        (identityPullbackBoundary T) t := by
    rw [lift_of_top_boundary_eq]
    exact congrArg
      (fun E => (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).boundaryList2 E t)
      hIdPullbackEq.symm
  have hBoundaryEq5 : MarkedBlowupSequence.boundarySupportExcept (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible) j t
      = listSupportExcept ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).boundaryList2
          (identityPullbackBoundary T) t) j :=
    (boundary_support_except_eq_list _ j t).trans (congrArg (fun L => listSupportExcept L j) h1)
  rw [hBoundaryEq5]
  exact hStageEq3

theorem boundary_support_subset_of_non_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    MarkedBlowupSequence.boundarySupport s t ⊆
      ⇑(boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t) ⁻¹'
        MarkedBlowupSequence.boundarySupportExcept (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) j (t + 1) := by
  have hIndexLt7 : j < (identityBlowupBoundary T j hj).length := by
    show j < (List.map (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hStageEq3 := boundary_support_subset_lift_preimage hres hno T j hj (identityBlowupTransformIdeal T j hj)
    (identityBlowupBoundary T j hj) s hpr hIndexLt7 t (le_of_lt ht)
  have h1 : (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary (t + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).boundaryList2
        (identityBlowupBoundary T j hj) t := by
    rw [lift_of_non_top_boundary_eq, prepend_identity_boundary_list_succ2]
  have hBoundaryEq5 : MarkedBlowupSequence.boundarySupportExcept (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) j (t + 1)
      = listSupportExcept ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
          s hpr).boundaryList2 (identityBlowupBoundary T j hj) t) j :=
    (boundary_support_except_eq_list _ j (t + 1)).trans (congrArg (fun L => listSupportExcept L j) h1)
  rw [hBoundaryEq5]
  exact hStageEq3

end BoundaryStepCompatibility

end SchemeGeometry

end
