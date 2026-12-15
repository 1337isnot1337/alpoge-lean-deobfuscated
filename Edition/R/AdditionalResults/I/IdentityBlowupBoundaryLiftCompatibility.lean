/- Reading edition
Combines initial boundary and ideal identities with stage invariants to prove marked
admissibility and compatibility of controlled ideals after prepending an identity blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.T.TrivialBoundaryDivisorRemoval
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.StrictTransformsAndClopenRestrictions
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.L.LiftedBoundaryResolutionCompatibility
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.R.ResidualFactorAfterMaxOrderFactorization
import R.AdditionalResults.O.OpenBoundaryStageCompatibility
import R.AdditionalResults.O.OpenBoundaryStageInvariantSuccessor
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
import R.AdditionalResults.C.ClopenRestrictionsOfBoundaryBlowups
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem drop_trivial_append_top {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : dropTrivial (L ++ [D]) = dropTrivial L := by
  subst hD
  unfold dropTrivial
  simp [List.filter_append]

private theorem comap_eq_self_of_eq_id {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem map_comap_id {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_comp_three {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem map_comap_three {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem ker_open_comp_iso {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem ker_subscheme_open_congr {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (hDataZ : Z' = Z) (hIndexJ : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst hDataZ
  subst hIndexJ
  rfl

private def boundarySubschemeInclusion2 (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundaryProblemOfNonTop T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem identity_blowup_transform_ideal_def (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    identityBlowupTransformIdeal T j hj =
      divideByIdealPower ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)) T.mult :=
  rfl

private theorem identity_blowup_boundary_def (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    identityBlowupBoundary T j hj =
      List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)] :=
  rfl

private theorem non_top_problem_boundary_eq (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundaryProblemOfNonTop T j hj).boundary =
      List.map (fun D => D.comap (boundarySubschemeInclusion2 T j hj))
        (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)) :=
  rfl

private theorem exceptional_pow_mul_of_eq_id {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (hIndexJ : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    exceptionalIdeal f Z ^ m * J = (I.comap g).comap f := by
  have h1 : exceptionalIdeal f Z = Z := by
    rw [exceptional_ideal_eq_comap]
    exact comap_eq_self_of_eq_id Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_eq_self_of_eq_id I g hg]
    exact comap_eq_self_of_eq_id I f hf
  rw [h1, h2]
  exact hIndexJ

private theorem support_subset_order_locus_comap_id {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ orderLocus I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ orderLocus (I.comap g) m := by
  rw [comap_eq_self_of_eq_id I g hg]
  exact h

private theorem identity_transform_ideal_eq (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    identityBlowupTransformIdeal T j hj = divideByIdealPower T.ideal (boundaryComponentIdeal T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)
      = boundaryComponentIdeal T j hj := by
    rw [exceptional_ideal_eq_comap]
    exact comap_eq_self_of_eq_id (boundaryComponentIdeal T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [identity_blowup_transform_ideal_def, h1, h2]

private theorem boundary_pow_mul_identity_transform (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal) :
    boundaryComponentIdeal T j hj ^ T.mult * identityBlowupTransformIdeal T j hj = T.ideal := by
  rw [identity_transform_ideal_eq]
  exact pow_mul_residual_of_exists T.ideal (boundaryComponentIdeal T j hj) T.mult hfac

private theorem identity_transform_power_bound (T : ResolutionProblem.{u})
    [AlgebraicGeometry.Smooth T.structureMap2] [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal) :
    IteratedIdealPowerBound T.base T.structureMap2 (identityBlowupTransformIdeal T j hj) T.mult :=
  iterated_power_bound_residual T.base T.structureMap2 (boundaryComponentIdeal T j hj) T.ideal (identityBlowupTransformIdeal T j hj) T.mult
    (boundary_pow_mul_identity_transform T j hj hfac).symm hSplit23 hPowerBound22

private theorem lifted_stage_structure_map_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t)
        T.structureMap2 :=
  rfl

private def boundaryCenterComplement (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((boundaryProblemOfNonTop T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (boundarySubschemeInclusion2 T j hj).base).obj (boundaryComponentIdeal T j hj).support.compl

private def initialCenterComplement (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3) : (s.toBlowupSequence2.obj2 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ boundaryCenterComplement T j hj

private theorem mem_initial_center_complement (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3) (x : ↥(s.toBlowupSequence2.obj2 0)) :
    x ∈ (initialCenterComplement T j hj s : Set ↥(s.toBlowupSequence2.obj2 0)) ↔
      (boundarySubschemeInclusion2 T j hj (s.isoZero.hom x)) ∉ ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem is_closed_initial_center_complement (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme))) :
    IsClosed ((initialCenterComplement T j hj s : Set ↥(s.toBlowupSequence2.obj2 0))) := by
  have h1 : ((initialCenterComplement T j hj s : Set ↥(s.toBlowupSequence2.obj2 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(boundarySubschemeInclusion2 T j hj) ⁻¹'
          ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem initial_support_subset_complement (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      ((initialCenterComplement T j hj s : Set ↥(s.toBlowupSequence2.obj2 0))) := by
  intro x hx
  have hIdealFactorization : T.ideal = boundaryComponentIdeal T j hj ^ T.mult * identityBlowupTransformIdeal T j hj :=
    (boundary_pow_mul_identity_transform T j hj hfac).symm
  have h1 : s.ideal 0 = ((boundaryProblemOfNonTop T j hj).ideal).comap s.isoZero.hom := s.boundary5
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((boundaryProblemOfNonTop T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap_iff ..).1 hx
  have h3 : boundarySubschemeInclusion2 T j hj (s.isoZero.hom x) ∈ ((identityBlowupTransformIdeal T j hj).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap_iff ..).1 h2
  have hfin : (boundarySubschemeInclusion2 T j hj (s.isoZero.hom x))
      ∉ ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact not_mem_residual_support_of_max_order (boundaryComponentIdeal T j hj) T.ideal
      (identityBlowupTransformIdeal T j hj) T.mult hIdealFactorization hSplit23 hmem h3
  exact (mem_initial_center_complement T j hj s x).mpr hfin

private theorem identity_blowup_boundary_snc (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (hSncBase : IsSimpleNormalCrossings T.structureMap2 T.boundary)
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 (boundaryComponentIdeal T j hj) T.boundary) :
    IsSimpleNormalCrossings T.structureMap2 (identityBlowupBoundary T j hj) := by
  have hE : IsSimpleNormalCrossings T.structureMap2
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hSncBase
  have hNormalCrossings : CenterHasNormalCrossings T.structureMap2 (boundaryComponentIdeal T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hNormalCrossings2
  have h := simple_normal_crossings_blowup T.structureMap2
    (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE hNormalCrossings
  rw [CategoryTheory.Category.id_comp] at h
  rw [identity_blowup_boundary_def]
  exact h

private theorem lt_identity_blowup_boundary_length (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (identityBlowupBoundary T j hj).length := by
  rw [identity_blowup_boundary_def, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem identity_boundary_eq_strict_append (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    identityBlowupBoundary T j hj =
      List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
          T.boundary ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)] := by
  rw [identity_blowup_boundary_def, map_comap_id]

private theorem lt_strict_transform_list_length (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
      (boundaryComponentIdeal T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem restricted_stage_embedding_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hres hno hpr
        (initialCenterComplement T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (initialCenterComplement T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (boundarySubschemeInclusion2 T j hj)) := by
  have e0 := boundaryStageMap_zero hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr
  rw [restrictedStageEmbedding_eq]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (initialCenterComplement T j hj s)) g) e0

private theorem comap_restricted_embedding_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (D : T.scheme.IdealSheafData) :
    D.comap (restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hres hno hpr
        (initialCenterComplement T j hj s) 0) =
      ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (initialCenterComplement T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (restricted_stage_embedding_zero hres hno T j hj s hpr)) ?_
  exact comap_comp_three (Scheme.Opens.ι (initialCenterComplement T j hj s)) s.isoZero.hom (boundarySubschemeInclusion2 T j hj) D

private theorem boundary_entry_eq_restricted_ker (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (identityBlowupBoundary T j hj)[j]'(lt_identity_blowup_boundary_length T j hj) =
      Scheme.Hom.ker (restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hres hno
        hpr (initialCenterComplement T j hj s) 0) := by
  have hL : (identityBlowupBoundary T j hj)[j]'(lt_identity_blowup_boundary_length T j hj)
      = strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [identity_boundary_eq_strict_append T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (lt_strict_transform_list_length T j hj), List.getElem_map]
  have hA : strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (boundaryCenterComplement T j hj)) (boundarySubschemeInclusion2 T j hj)) := by
    rw [strict_transform_ideal_eq_ker, strict_transform_inclusion_eq, strict_transform_open_eq]
    exact ker_subscheme_open_congr (boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩)
      ((boundaryComponentIdeal T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have hKerEq : Scheme.Hom.ker (restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s
        hres hno hpr (initialCenterComplement T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (boundaryCenterComplement T j hj)) (boundarySubschemeInclusion2 T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (restricted_stage_embedding_zero hres hno T j hj s hpr)) ?_
    exact ker_open_comp_iso s.isoZero (boundaryCenterComplement T j hj) (boundarySubschemeInclusion2 T j hj)
  rw [hL, hA]
  exact hKerEq.symm

private theorem drop_trivial_boundary_comap_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    dropTrivial (List.map (fun D => D.comap (restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hres hno hpr (initialCenterComplement T j hj s) 0))
        ((identityBlowupBoundary T j hj).eraseIdx j)) =
      dropTrivial (List.map (fun D => D.comap (Scheme.Opens.ι (initialCenterComplement T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (identityBlowupBoundary T j hj).eraseIdx j
      = (List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
            (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj)] := by
    rw [identity_boundary_eq_strict_append T j hj,
      List.eraseIdx_append_of_lt_length (lt_strict_transform_list_length T j hj)]
  have hlen : ((List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
      (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (lt_strict_transform_list_length T j hj), List.length_map]
  have hTakeErase : List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)
      = (List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
          (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (boundaryProblemOfNonTop T j hj).boundary =
      List.map (fun D => D.comap (boundarySubschemeInclusion2 T j hj))
        ((List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
          (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [non_top_problem_boundary_eq, hTakeErase]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (boundarySubschemeInclusion2 T j hj))
        ((List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
          (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (boundaryProblemOfNonTop T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have hMapComap : List.map (fun D => D.comap (Scheme.Opens.ι (initialCenterComplement T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (initialCenterComplement T j hj s)))
          ((List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
            (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact map_comap_three (Scheme.Opens.ι (initialCenterComplement T j hj s)) s.isoZero.hom
      (boundarySubschemeInclusion2 T j hj) _
  have hIdComap : (((exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme)
        (boundaryComponentIdeal T j hj)).comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (initialCenterComplement T j hj s)) = ⊤ := by
    rw [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]
    exact (SchemeGeometry.restrict_ideal_eq_top_iff
      (((boundaryComponentIdeal T j hj).comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom)
      (initialCenterComplement T j hj s)).mpr
      (fun x hx hmem => ((mem_initial_center_complement T j hj s x).mp hx)
        ((Scheme.IdealSheafData.mem_support_comap_iff ..).1
          ((Scheme.IdealSheafData.mem_support_comap_iff ..).1 hmem)))
  have hComapEq : (fun D : T.scheme.IdealSheafData =>
        D.comap (restrictedStageEmbedding T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hres hno hpr
          (initialCenterComplement T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (initialCenterComplement T j hj s))) :=
    funext (fun D => comap_restricted_embedding_zero hres hno T j hj s hpr D)
  have key : dropTrivial (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (initialCenterComplement T j hj s)))
        ((identityBlowupBoundary T j hj).eraseIdx j))
      = dropTrivial (List.map (fun D => D.comap (Scheme.Opens.ι (initialCenterComplement T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (initialCenterComplement T j hj s)))
          ((identityBlowupBoundary T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (initialCenterComplement T j hj s)))
            ((List.map (strictTransformIdeal (CategoryTheory.CategoryStruct.id T.scheme)
              (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j)
          ++ [(((exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme)
              (boundaryComponentIdeal T j hj)).comap (boundarySubschemeInclusion2 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (initialCenterComplement T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, drop_trivial_append_top _ _ hIdComap]
    exact congrArg dropTrivial hMapComap.symm
  refine Eq.trans (congrArg (fun f => dropTrivial
    (List.map f ((identityBlowupBoundary T j hj).eraseIdx j))) hComapEq) ?_
  exact key

theorem open_boundary_invariant_all_stages (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j] = Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : dropTrivial
        (List.map (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      dropTrivial (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact open_boundary_stage_invariant_zero hres hno T j hj I₀ E₀ s hpr U₀ hSnc4 hIndexLt7 hGetEq hcmp
  | succ n ih =>
      exact OpenBoundaryStageInvariant.succ3 (ih (Nat.le_of_succ_le ht)) hPowerBound22 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem exists_non_top_open_stage_invariant (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hTop17 : boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (baseField2 : (boundaryProblemOfNonTop T j hj).Valid3)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hSmoothBoundary : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundaryComponentIdeal T j hj).subschemeι T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 (boundaryComponentIdeal T j hj) T.boundary)
    (hSupportSubset4 : ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) ⊆ orderLocus T.ideal T.mult)
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toBlowupSequence2.obj2 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0)) ⊆
        (U₀ : Set ↥(s.toBlowupSequence2.obj2 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
        IteratedIdealPowerBound T.base T.structureMap2 (identityBlowupTransformIdeal T j hj) T.mult) ∧
      (∀ [smoothInst : AlgebraicGeometry.Smooth T.structureMap2]
         [locallyFiniteTypeInst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
         [charZeroInst : CharZero T.base],
        ∀ t ≤ s.length,
          OpenBoundaryStageInvariant hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, hBoundarySnc, hSncBase⟩ := id hV
  refine ⟨initialCenterComplement T j hj s, is_closed_initial_center_complement T j hj s hopen,
    initial_support_subset_complement T j hj s hSplit23 hfac, ?_, ?_⟩
  · intro hLocFiniteType
    have : AlgebraicGeometry.Smooth T.structureMap2 := hBoundarySnc
    exact identity_transform_power_bound T hSplit23 hPowerBound22 j hj hfac
  · intro hSmooth hLocFiniteType hCharZero4 t ht
    have : AlgebraicGeometry.Smooth T.structureMap2 := hSmooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hLocFiniteType
    have : CharZero T.base := hCharZero4
    exact open_boundary_invariant_all_stages hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr
      (initialCenterComplement T j hj s) (identity_transform_power_bound T hSplit23 hPowerBound22 j hj hfac) hm baseField2 hlift
      (is_closed_initial_center_complement T j hj s hopen) (initial_support_subset_complement T j hj s hSplit23 hfac)
      (identity_blowup_boundary_snc T j hj hb hSncBase hNormalCrossings2) (lt_identity_blowup_boundary_length T j hj)
      (boundary_entry_eq_restricted_ker hres hno T j hj s hpr)
      (drop_trivial_boundary_comap_zero hres hno T j hj s hpr) t ht

theorem prepend_identity_controlled_ideal_one (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).controlledIdeal
        T.ideal T.mult 1 =
      (identityBlowupTransformIdeal T j hj).comap
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
          s hpr).isoZero.hom := by
  rw [BlowupSequenceData.controlledIdeal_succ, BlowupSequenceData.controlledIdeal_zero, BlowupSequenceData.prependIdentityBlowup_isoZero,
    BlowupSequenceData.prependIdentityBlowup_map_zero, BlowupSequenceData.prependIdentityBlowup_center_zero]
  exact (Scheme.IdealSheafData.comap_id (identityBlowupTransformIdeal T j hj)).symm

theorem prepend_identity_boundary_list_one (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).boundaryList2
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).isoZero.hom)
        (identityBlowupBoundary T j hj) := by
  rw [BlowupSequenceData.boundaryList_succ, BlowupSequenceData.boundaryList_zero, BlowupSequenceData.prependIdentityBlowup_isoZero,
    BlowupSequenceData.prependIdentityBlowup_map_zero, BlowupSequenceData.prependIdentityBlowup_center_zero]
  exact (map_comap_id (identityBlowupBoundary T j hj)).symm

theorem non_top_lift_marked_admissible (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (baseField2 : (boundaryProblemOfNonTop T j hj).Valid3)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hSmooth31 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundaryComponentIdeal T j hj).subschemeι T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 (boundaryComponentIdeal T j hj) T.boundary)
    (hsup : ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) ⊆ orderLocus T.ideal T.mult)
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme))) :
    (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary := by
  obtain ⟨U₀, hUClosed, hU0Spec, hUZeroSpec2, hinv⟩ :=
    exists_non_top_open_stage_invariant hres hno hlift T hV hSplit23 hPowerBound22 j hj hDataZ hb baseField2 s hpr hSmooth31 hNormalCrossings2
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, hBoundarySnc, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hft
  have : AlgebraicGeometry.Smooth T.structureMap2 := hBoundarySnc
  obtain ⟨hFactorLeft, hFactorRight⟩ := hfac
  have hCompLeft := prepend_identity_controlled_ideal_one hres hno T j hj hb s hpr
  have hCompRight := prepend_identity_boundary_list_one hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).proj 0)
      T.structureMap2 = T.structureMap2 := by
    rw [BlowupSequenceData.prepend_identity_proj_zero]
    exact CategoryTheory.Category.id_comp T.structureMap2
  have hlen : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).length
      = s.length + 1 := by
    rw [BlowupSequenceData.prependIdentityBlowup_length, lift_boundary_resolution_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨hFactorLeft, ?_⟩
        rw [BlowupSequenceData.prependIdentityBlowup_map_zero, BlowupSequenceData.prependIdentityBlowup_center_zero,
          BlowupSequenceData.controlledIdeal_zero, BlowupSequenceData.prependIdentityBlowup_isoZero]
        exact exceptional_pow_mul_of_eq_id T.ideal (boundaryComponentIdeal T j hj) hFactorLeft T.mult hFactorRight _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prependIdentityBlowup_map_succ, BlowupSequenceData.prependIdentityBlowup_center_succ,
          BlowupSequenceData.prepend_identity_controlled_ideal_succ (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
            T.ideal (identityBlowupTransformIdeal T j hj) T.mult hCompLeft n]
        exact (hinv (n + 1) hn).exceptional_factor_of_invariant n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [BlowupSequenceData.prependIdentityBlowup_center_zero, BlowupSequenceData.controlledIdeal_zero,
          BlowupSequenceData.prependIdentityBlowup_isoZero]
        exact support_subset_order_locus_comap_id T.ideal (boundaryComponentIdeal T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prependIdentityBlowup_center_succ,
          BlowupSequenceData.prepend_identity_controlled_ideal_succ (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
            T.ideal (identityBlowupTransformIdeal T j hj) T.mult hCompLeft n]
        exact (hinv n (Nat.le_of_lt hn)).center_support_subset_orderLocus2 hUZeroSpec2 hm baseField2 hUClosed
          hU0Spec hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact hSmooth31
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prependIdentityBlowup_center_succ, BlowupSequenceData.prepend_identity_proj_succ]
        exact lift_boundary_center_smooth hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have hStepData : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).boundaryList2
            T.boundary 0 = T.boundary := by
          rw [BlowupSequenceData.boundaryList_zero, BlowupSequenceData.prependIdentityBlowup_isoZero]
          exact map_comap_id T.boundary
        rw [h0, hStepData]
        exact hNormalCrossings2
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).center_normalCrossings_boundary hlift hm baseField2 hUClosed hU0Spec hn
        rw [lifted_stage_structure_map_eq] at h4
        rw [BlowupSequenceData.prependIdentityBlowup_center_succ, BlowupSequenceData.prepend_identity_proj_succ,
          BlowupSequenceData.prepend_identity_boundary_list_succ (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
            T.boundary (identityBlowupBoundary T j hj) hCompRight n]
        exact h4

theorem non_top_lift_controlled_ideal_comap (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (baseField2 : (boundaryProblemOfNonTop T j hj).Valid3)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hSmooth31 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundaryComponentIdeal T j hj).subschemeι T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 (boundaryComponentIdeal T j hj) T.boundary)
    (hsup : ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) ⊆ orderLocus T.ideal T.mult)
    (hfac : ∃ J, boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
              (identityBlowupBoundary T j hj) s hpr)).controlledIdeal T.ideal T.mult (t + 1)).comap
        (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    exists_non_top_open_stage_invariant hres hno hlift T hV hSplit23 hPowerBound22 j hj hDataZ hb baseField2 s hpr hSmooth31 hNormalCrossings2
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, hBoundarySnc, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hft
  have : AlgebraicGeometry.Smooth T.structureMap2 := hBoundarySnc
  rw [BlowupSequenceData.prepend_identity_controlled_ideal_succ (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
      T.ideal (identityBlowupTransformIdeal T j hj) T.mult
      (prepend_identity_controlled_ideal_one hres hno T j hj hb s hpr) t]
  exact (hinv t ht).controlledIdeal_comap_boundaryStage ht

end BoundaryStepCompatibility

end SchemeGeometry

end
