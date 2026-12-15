/- Reading edition
Defines compatibility of resolution algorithms with field base change and smooth pullback
below a dimension, and combines boundary restriction axioms to show the boundary step
algorithm is compatible with field base change.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.T.TrimmingUnitCentersFunctoriality
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BoundaryStepCompatibility

def FieldExtensionCompatible (n : ℕ) (L : ResolutionAlgorithm.{u}) : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
      ((T.baseChange2 K f).withBoundary E').Valid3 →
      ((T.baseChange2 K f).withBoundary E').dim < n →
      IsSequencePullback (fieldBaseChangeProjection T K f)
        (L ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2 (L T).toBlowupSequence2

def SmoothPullbackCompatible (n : ℕ) (L : ResolutionAlgorithm.{u}) : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        IsSequencePullback h
          (L ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2 (L T).toBlowupSequence2

theorem fieldExtensionCompatible_of_tower (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) : FieldExtensionCompatible n L :=
  hL.fieldExtension

theorem smoothPullbackCompatible_of_tower (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) : SmoothPullbackCompatible n L :=
  hL.dimStep

private theorem algorithm_heq_of_eq (L : ResolutionAlgorithm.{u}) {A B : ResolutionProblem.{u}} (h : A = B) :
    HEq (L A).toBlowupSequence2 (L B).toBlowupSequence2 := by
  cases h; rfl

structure BoundaryRestrictionAxioms : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  comap_field_base_change_ne_top :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (fieldBaseChangeProjection T K f) ≠ ⊤
  restricted_dim_field_base_change :
    ∀ (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
      (hIndexLt7 : j < E'.length)
      (hD : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.baseChange2 K f).scheme.IdealSheafData)
      (pulledBoundary2 : List (T.baseChange2 K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
      (hSnc5 : ResolutionProblem.BoundaryEquiv
        (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, hIndexLt7⟩).subscheme ⟶ ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        ResolutionProblem.BoundaryEquiv ((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).boundary E'' ∧
        e ≫ fieldBaseChangeProjection (restrictedBoundaryProblem T j hj I₀ E₀) K f =
          boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
            (E'.get ⟨j, hIndexLt7⟩) hD ∧
        e ≫ (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').structureMap2 =
          (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2 ∧
        ResolutionProblem.BoundaryEquiv
          (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
            (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.baseChange2 K f).subst (E'.get ⟨j, hIndexLt7⟩).subscheme
              ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
              (I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
                (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))).Valid3 →
          (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').Valid3) ∧
        (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').dim =
          ((T.baseChange2 K f).subst (E'.get ⟨j, hIndexLt7⟩).subscheme
              ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2)
              (I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
                (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))).dim
  baseChangeField :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
      identityPullbackIdeal ((T.baseChange2 K f).withBoundary E') =
        (identityPullbackIdeal T).comap (fieldBaseChangeProjection T K f)
  residueField3 :
    ∀ (T : ResolutionProblem.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary →
      j < E'.length →
      ResolutionProblem.BoundaryEquiv
        (List.take (E'.length - 1)
          ((identityPullbackBoundary ((T.baseChange2 K f).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j)))
  finalExists :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.OrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
        ∀ (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary →
          ((T.baseChange2 K f).withBoundary E').Valid3 →
          boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
            (boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          identityBlowupTransformIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
            (identityBlowupTransformIdeal T j hj).comap (fieldBaseChangeProjection T K f)
  finalSmooth :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.OrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
        ∀ (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary →
          ((T.baseChange2 K f).withBoundary E').Valid3 →
          boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
            (boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          ResolutionProblem.BoundaryEquiv
            (List.take (E'.length - 1)
              ((identityBlowupBoundary ((T.baseChange2 K f).withBoundary E') j hIndexLt7).eraseIdx j))
            (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
              (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)))

private theorem restricted_fieldBaseChange_pullback (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (IdealSheafData2 : BoundaryRestrictionAxioms.{u}) (n : ℕ) (L : ResolutionAlgorithm.{u})
    (hfe : FieldExtensionCompatible n L) (hSmooth31 : SmoothPullbackCompatible n L) (j : ℕ)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (orderLocus T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hDimLe15 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hIndexLt7 : j < E'.length)
    (hcs' : (orderLocus ((T.baseChange2 K f).withBoundary E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChange2 K f).scheme.IdealSheafData)
    (pulledBoundary2 : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
    (hE : ResolutionProblem.BoundaryEquiv (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hStdRestricted : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3)
    (hStdPulled : (restrictedBoundaryProblem ((T.baseChange2 K f).withBoundary E') j hIndexLt7 I₀' pulledBoundary2).Valid3) :
    IsSequencePullback
      (boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hIndexLt7⟩) hD)
      (L (restrictedBoundaryProblem ((T.baseChange2 K f).withBoundary E') j hIndexLt7 I₀' pulledBoundary2)).toBlowupSequence2
      (L (restrictedBoundaryProblem T j hj I₀ E₀)).toBlowupSequence2 := by
  obtain ⟨E'', e, heProp, hSurjE, ha, hb, hc, hSmoothE, hValidOf, hfd⟩ :=
    IdealSheafData2.restricted_dim_field_base_change T j hj K f E' hIndexLt7 hD I₀ E₀ I₀' pulledBoundary2 hI hE
  have hValid : (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').Valid3 := hValidOf hStdPulled
  have hDimLt : (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (hAlgorithm.restricted_boundary_dim_lt ((T.baseChange2 K f).withBoundary E') hV' hcs' j hIndexLt7 I₀' pulledBoundary2)
      hDimLe15
  have hDimLtN : (restrictedBoundaryProblem T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (restrictedBoundaryProblem T j hj I₀ E₀) hStdRestricted hDimLtN K f E'' ha hValid hDimLt
  have hsq : boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hIndexLt7⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ fieldBaseChangeProjection T K f :=
    subscheme_map_comm (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD
  have hComapIdealE : (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι := by
    have hComapComp := IdealSheafData2.comap_comap _ _ _ e
      (fieldBaseChangeProjection (restrictedBoundaryProblem T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have hCongrSub := congrArg
      (fun (φ : (E'.get ⟨j, hIndexLt7⟩).subscheme ⟶ (restrictedBoundaryProblem T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have hComapBase := IdealSheafData2.comap_comap _ _ _
      (boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hIndexLt7⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have hCongrT := congrArg
      (fun (φ : (E'.get ⟨j, hIndexLt7⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have hComapSub := IdealSheafData2.comap_comap _ _ _ (E'.get ⟨j, hIndexLt7⟩).subschemeι
      (fieldBaseChangeProjection T K f) I₀
    have hCongrIdeal := congrArg
      (fun (I : (T.baseChange2 K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι) hI
    exact hComapComp.trans (hCongrSub.trans (hComapBase.trans (hCongrT.trans (hComapSub.symm.trans hCongrIdeal.symm))))
  have hPullbackEq : ((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))
      = restrictedBoundaryProblem ((T.baseChange2 K f).withBoundary E') j hIndexLt7 I₀' pulledBoundary2 :=
    congrArg (fun I => (T.baseChange2 K f).subst (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) I
        (List.map (fun (D : (T.baseChange2 K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))) hComapIdealE
  have hbe : ResolutionProblem.BoundaryEquiv
      ((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
        (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))) := hSmoothE.symm
  have hva : (((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))).Valid3 := by
    rw [hPullbackEq]; exact hStdPulled
  have hPullbackBdry : (((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j)))).dim < n := by
    rw [hPullbackEq]
    exact lt_of_lt_of_le
      (hAlgorithm.restricted_boundary_dim_lt ((T.baseChange2 K f).withBoundary E') hV' hcs' j hIndexLt7 I₀' pulledBoundary2)
      hDimLe15
  have h2 := @hSmooth31 (((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'') hValid hDimLt
      (E'.get ⟨j, hIndexLt7⟩).subscheme
      ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e heProp hSurjE hc
      (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
        (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))) hbe hva hPullbackBdry
  have h4 : IsSequencePullback
      (boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hIndexLt7⟩) hD)
      (L (((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
          (E'.get ⟨j, hIndexLt7⟩).subscheme
          ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).withBoundary
          (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
            (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))))).toBlowupSequence2
      (L (restrictedBoundaryProblem T j hj I₀ E₀)).toBlowupSequence2 := by
    rw [← hb]
    exact h2.comp h1
  have hLPullback : (L (((((restrictedBoundaryProblem T j hj I₀ E₀).baseChange2 K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme
        ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (T.baseChange2 K f).structureMap2) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (pulledBoundary2.eraseIdx j))))).toBlowupSequence2
      = (L (restrictedBoundaryProblem ((T.baseChange2 K f).withBoundary E') j hIndexLt7 I₀' pulledBoundary2)).toBlowupSequence2 :=
    eq_of_heq (algorithm_heq_of_eq L hPullbackEq)
  exact (congrArg (fun t : BlowupSequence2 (E'.get ⟨j, hIndexLt7⟩).subscheme =>
      IsSequencePullback
        (boundaryRestrictionMap T j hj I₀ E₀ (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
          (E'.get ⟨j, hIndexLt7⟩) hD) t (L (restrictedBoundaryProblem T j hj I₀ E₀)).toBlowupSequence2) hLPullback).mp h4

theorem boundaryRestriction_baseChange (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (IdealSheafData2 : BoundaryRestrictionAxioms.{u}) (n : ℕ) (L : ResolutionAlgorithm.{u})
    (hfe : FieldExtensionCompatible n L) (hSmooth31 : SmoothPullbackCompatible n L) (j : ℕ) :
    BoundaryRestrictionBaseChange n L j := by
  constructor
  · intro T hV hdim hO hDiffPower2 hj hcs K instNumberField2 instC f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs'
      hDataZ hZ'
    exact restricted_fieldBaseChange_pullback hres hAlgorithm IdealSheafData2 n L hfe hSmooth31 j T hV hdim hj hcs K f E' hV' hDimLe15
      hIndexLt7 hcs' (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2)
      (identityPullbackIdeal T) (identityPullbackBoundary T)
      (identityPullbackIdeal ((T.baseChange2 K f).withBoundary E'))
      (identityPullbackBoundary ((T.baseChange2 K f).withBoundary E'))
      (IdealSheafData2.baseChangeField T K f E')
      (IdealSheafData2.residueField3 T j hj K f E' hBoundaryEquiv hTakeEq2 hIndexLt7)
      (hAlgorithm.fibreStep T hV hO hDiffPower2 j hj hDataZ)
      (hAlgorithm.fibreStep ((T.baseChange2 K f).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hZ')
  · intro T hV hdim hO hDiffPower2 hj hcs K instNumberField2 instC f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs'
      hDataZ hZ'
    have hZ2 : boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 ≠ ⊤ := by
      rw [hZ']
      exact IdealSheafData2.comap_field_base_change_ne_top T K f (boundaryComponentIdeal T j hj) hDataZ
    exact restricted_fieldBaseChange_pullback hres hAlgorithm IdealSheafData2 n L hfe hSmooth31 j T hV hdim hj hcs K f E' hV' hDimLe15
      hIndexLt7 hcs' (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2)
      (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
      (identityBlowupTransformIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
      (identityBlowupBoundary ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
      (IdealSheafData2.finalExists T hV hO j hj K f E' hBoundaryEquiv hIndexLt7 hTakeEq2 hV' hZ')
      (IdealSheafData2.finalSmooth T hV hO j hj K f E' hBoundaryEquiv hIndexLt7 hTakeEq2 hV' hZ')
      (hAlgorithm.stageCondition T hV hO hDiffPower2 j hj hDataZ)
      (hAlgorithm.stageCondition ((T.baseChange2 K f).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hZ2)

theorem stepAlgorithm_fieldBaseChange_pullback
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStrictCompat : BoundaryFieldBaseChangeHypotheses.{u})
    (IdealSheafData2 : BoundaryRestrictionAxioms.{u}) (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ)
    (hInduction11 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      orderLocus T.ideal T.mult ≠ ∅ → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hDimLe15 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    IsSequencePullback (fieldBaseChangeProjection T K f)
      (((resolutionComponents hres).stepAlgorithm L j ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) :=
  boundary_step_sequence_base_change hres hAlgorithm hbc hStrictCompat n L j
    (boundaryRestriction_baseChange hres hAlgorithm IdealSheafData2 n L
      (fieldExtensionCompatible_of_tower n L O hL)
      (smoothPullbackCompatible_of_tower n L O hL) j)
    hInduction11 T hV hdim hO hDiffPower2 hj K f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7

theorem stepAlgorithm_fieldBaseChange_related
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStrictCompat : BoundaryFieldBaseChangeHypotheses.{u})
    (IdealSheafData2 : BoundaryRestrictionAxioms.{u}) (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ)
    (hInduction11 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      orderLocus T.ideal T.mult ≠ ∅ → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hDimLe15 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    isPullbackAfterOmittingEmptyCenters (fieldBaseChangeProjection T K f)
      (((resolutionComponents hres).stepAlgorithm L j ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) :=
  boundary_step_trimmed_base_change hres hAlgorithm hbc hStrictCompat n L j
    (boundaryRestriction_baseChange hres hAlgorithm IdealSheafData2 n L
      (fieldExtensionCompatible_of_tower n L O hL)
      (smoothPullbackCompatible_of_tower n L O hL) j)
    hInduction11
    (fun S hS hDLe hValuationAux hDegLe hjS i hi =>
      stepAlgorithm_centers_nonempty hres hAlgorithm n L O hL j S hS hDLe hValuationAux hDegLe hjS i hi)
    (fun _Y s hs => BlowupSequence2.trim_iso_of_centers_ne_top s hs)
    T hV hdim hO hDiffPower2 hj K f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7

end BoundaryStepCompatibility

end SchemeGeometry
