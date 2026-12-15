/- Reading edition
Establishes a pullback square for a boundary component after field extension and compares
dimensions of the corresponding restricted resolution problems.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.S.SubschemeComapPullbackSquare
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.R.ResolutionCompatibilityUnderFieldExtension
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.B.BoundaryComponentsUnderFlatFieldPullback
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem smooth_of_iso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem surjective_of_is_iso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comap_congr2 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem map_comap_comp {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem map_comap_congr_hom {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem boundary_equiv_congr_right {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv A B) (hB : B = B') : ResolutionProblem.BoundaryEquiv A B' :=
  hB ▸ h

private theorem boundary_subscheme_field_pullback (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.baseChange2 K f).scheme.IdealSheafData)
    (hDataZ : Z = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f)) :
    IsPullback (subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) Z hDataZ)
      (Z.subschemeι ≫ (T.baseChange2 K f).structureMap2)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
      (fieldSpecMap T.base K f) := by
  have h2 : IsPullback (fieldBaseChangeProjection T K f) ((T.baseChange2 K f).structureMap2) T.structureMap2
      (fieldSpecMap T.base K f) := IsPullback.of_hasPullback _ _
  exact (comap_subscheme_isPullback _ _ (fieldBaseChangeProjection T K f)
    (T.boundary.get ⟨j, hj⟩) Z hDataZ).paste_vert h2

theorem restricted_dim_field_base_change (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData) (hIndexLt7 : j < E'.length)
    (hBoundaryGet2 : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChange2 K f).scheme.IdealSheafData)
    (boundaryList4 : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hDisjoint18 : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
    (hBoundaryEquiv4 : ResolutionProblem.BoundaryEquiv (List.take (E'.length - 1) (boundaryList4.eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, hIndexLt7⟩).subscheme ⟶ ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      ResolutionProblem.BoundaryEquiv E'' ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
            (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) =
          boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
            (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 ∧
      e ≫ (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').structureMap2 =
          (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2 ∧
      ResolutionProblem.BoundaryEquiv
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (boundaryList4.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.baseChange2 K f).subst (E'.get ⟨j, hIndexLt7⟩).subscheme
            ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
            (I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
              (List.take (E'.length - 1) (boundaryList4.eraseIdx j)))).Valid3 →
          (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').Valid3) ∧
      (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').dim =
        ((T.baseChange2 K f).subst (E'.get ⟨j, hIndexLt7⟩).subscheme
            ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
            (I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
              (List.take (E'.length - 1) (boundaryList4.eraseIdx j)))).dim := by
  classical
  subst hDisjoint18
  have hsq : IsPullback
      (subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2)
      ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
      (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
      (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) :=
    boundary_subscheme_field_pullback T j hj K f (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
        (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
        (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f))
      (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
      (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨pbIso, hfst, hsnd, hIsoCompat, hIsoCond⟩ :
      ∃ pbIso : _ ≅ _,
        pbIso.hom ≫ CategoryTheory.Limits.pullback.fst (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
              (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) =
            subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 ∧
          pbIso.hom ≫ CategoryTheory.Limits.pullback.snd (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
              (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2 ∧
          pbIso.inv ≫ subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 =
            CategoryTheory.Limits.pullback.fst (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
              (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) ∧
          pbIso.inv ≫ ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) =
            CategoryTheory.Limits.pullback.snd (restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
              (fieldSpecMap (restrictedBoundaryProblem T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have hBaseChangeSpec2 : boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2
      = subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 := rfl
  have hbe := boundary_equiv_subscheme_comap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (boundaryList4.eraseIdx j)) hBoundaryEquiv4
  refine ⟨List.map (fun D : (E'.get ⟨j, hIndexLt7⟩).subscheme.IdealSheafData => D.comap pbIso.inv)
      (List.map (fun D : (T.baseChange2 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι) (List.take (E'.length - 1) (boundaryList4.eraseIdx j))),
      pbIso.hom, ?_, ?_, ?_, hfst.trans hBaseChangeSpec2.symm, hsnd, ?_, ?_,
      scheme_dim_nat_eq_of_iso pbIso.symm⟩
  · exact smooth_of_iso pbIso.hom
  · exact surjective_of_is_iso pbIso.hom
  · exact boundary_equiv_congr_right (ResolutionProblem.BoundaryEquiv.comap2 pbIso.inv hbe)
      (((map_comap_comp pbIso.inv (subschemeComapMap (fieldBaseChangeProjection T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2) _).trans
          (map_comap_congr_hom hIsoCompat _)).trans
        (ResolutionProblem.base_change_boundary (restrictedBoundaryProblem T j hj I₀ E₀) K f).symm)
  · exact boundary_equiv_congr_right (ResolutionProblem.BoundaryEquiv.refl2 _)
      (((map_comap_comp pbIso.hom pbIso.inv _).trans
          (map_comap_congr_hom pbIso.hom_inv_id _)).trans (map_comap_id_boundary _ _)).symm
  · intro hS
    have hTransfer := standard_of_iso_pullback pbIso.symm
      ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
      ((I₀.comap (fieldBaseChangeProjection T K f)).comap (E'.get ⟨j, hIndexLt7⟩).subschemeι) T.mult
      (List.map (fun D : (T.baseChange2 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι) (List.take (E'.length - 1) (boundaryList4.eraseIdx j))) hS
    have hp : pbIso.symm.hom ≫ ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
        = ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).structureMap2 := hIsoCond
    have s1 : (I₀.comap (fieldBaseChangeProjection T K f)).comap (E'.get ⟨j, hIndexLt7⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (subschemeComapMap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2) :=
      (comap_subscheme_comap_map (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hIndexLt7⟩) hBoundaryGet2 I₀).symm
    have hI : ((I₀.comap (fieldBaseChangeProjection T K f)).comap
          (E'.get ⟨j, hIndexLt7⟩).subschemeι).comap pbIso.symm.hom
        = ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, hIndexLt7⟩).subscheme.IdealSheafData => J.comap pbIso.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ pbIso.symm.hom _).symm.trans
            (comap_congr2 hIsoCompat _)).trans
          (ResolutionProblem.base_change_ideal (restrictedBoundaryProblem T j hj I₀ E₀) K f).symm)
    exact is_standard_congr hp hI rfl rfl hTransfer

end BoundaryStepCompatibility

end SchemeGeometry
