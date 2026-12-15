/- Reading edition
Establishes independence from the recursive dimension bound and combines descent and unit
boundary hypotheses to identify the algorithm’s blowup sequence with a sequence descended
from the coefficient cover.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem IsSequencePullback.congr_morphism {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X} (h : IsSequencePullback g t s) (hg : g = g') :
    IsSequencePullback g' t s := by
  subst hg
  exact h

theorem IsSequencePullback.congr_source_sequence {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence2 X'} {s : BlowupSequence2 X} (h : IsSequencePullback g t s) (ht : t = t') :
    IsSequencePullback g t' s := by
  subst ht
  exact h

theorem IsSequencePullback.congr_target_sequence {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s s' : BlowupSequence2 X} (h : IsSequencePullback g t s) (hs : s = s') :
    IsSequencePullback g t s' := by
  subst hs
  exact h

theorem IsSequencePullback.of_comp_flat_pullback {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : BlowupSequence2 Q} {s : BlowupSequence2 X}
    (hu : IsSequencePullback (φ ≫ h) u s) :
    IsSequencePullback φ u (s.flatPullback h) := by
  have ht : IsSequencePullback h (s.flatPullback h) s :=
    is_sequence_pullback_flat_pullback s h
  have hw : IsSequencePullback φ ((s.flatPullback h).flatPullback φ) (s.flatPullback h) :=
    is_sequence_pullback_flat_pullback (s.flatPullback h) φ
  have hwc : IsSequencePullback (φ ≫ h) ((s.flatPullback h).flatPullback φ) s := hw.comp ht
  exact hw.of_source_iso (hwc.unique_up_to_iso hu)

theorem comap_ne_top_iff_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h hIndexJ
    apply h
    rw [hIndexJ, htop]
  · intro hIndexJ h
    apply hIndexJ
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace CoordinateCoverStage

theorem adapted_hypersurface_of_heq {T₁ T₂ : ResolutionProblem.{u}} (hT : T₁ = T₂)
    (hLeftFiniteType : AlgebraicGeometry.LocallyOfFiniteType T₁.structureMap2)
    (hRightFiniteType : AlgebraicGeometry.LocallyOfFiniteType T₂.structureMap2)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := hRightFiniteType;
      IsAdaptedHypersurface T₂.base T₂.structureMap2 T₂.ideal T₂.mult H₂) :
    haveI := hLeftFiniteType;
      IsAdaptedHypersurface T₁.base T₁.structureMap2 T₁.ideal T₁.mult H₁ := by
  subst hT
  have hEqH : H₁ = H₂ := eq_of_heq hH
  subst hEqH
  exact h

theorem snc_of_boundary_heq {T₁ T₂ : ResolutionProblem.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : IsSimpleNormalCrossings T₂.structureMap2 L₂) :
    IsSimpleNormalCrossings T₁.structureMap2 L₁ := by
  subst hT
  have hLEq : L₁ = L₂ := eq_of_heq hL
  subst hLEq
  exact h

theorem smooth_comap_order_locus_empty (T : ResolutionProblem.{u}) (hWitness : T.Valid3) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    orderLocus (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases hWitness
    assumption
  have hSmooth : AlgebraicGeometry.Smooth T.structureMap2 := by
    cases hWitness
    assumption
  rw [order_locus_comap_smooth T.base T.structureMap2 h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem final_problem_dim_le (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim ≤ S.dim :=
  hCoverCenter.sequenceGeometry S hV s.toPrincipalization2 s.length le_rfl

private theorem append_recursive_eq_of_dim_le (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (T₁ T₂ : ResolutionProblem.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3) (hS : S.dim ≤ T₁.dim)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep offset5 : ℕ) :
    CoordinateCoverResolution.appendRecursiveResolution hinv T₁ (indexedRecursiveResolutions A T₁) S s extra keep offset5 =
      CoordinateCoverResolution.appendRecursiveResolution hinv T₂ (indexedRecursiveResolutions A T₂) S s extra keep offset5 := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)
  · have h1 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (final_problem_dim_le hCoverCenter S hV s hft extra keep) hS
    exact (CoordinateCoverResolutionEquations.append_recursive_of_dim_le hinv T₁ (indexedRecursiveResolutions A T₁) S s extra keep offset5
        hft h1).trans
      (CoordinateCoverResolutionEquations.append_recursive_of_dim_le hinv T₂ (indexedRecursiveResolutions A T₂) S s extra keep offset5
        hft (le_trans h1 hdim)).symm
  · exact (CoordinateCoverResolutionEquations.append_recursive_of_not_locally_ft hinv T₁ (indexedRecursiveResolutions A T₁) S s extra
        keep offset5 hft).trans
      (CoordinateCoverResolutionEquations.append_recursive_of_not_locally_ft hinv T₂ (indexedRecursiveResolutions A T₂) S s extra
        keep offset5 hft).symm

private theorem iterate_boundary_eq_of_dim_le (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (T₁ T₂ : ResolutionProblem.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    CoordinateCoverResolution.iterateBoundaryResolution hinv T₁ (indexedRecursiveResolutions A T₁) S j =
      CoordinateCoverResolution.iterateBoundaryResolution hinv T₂ (indexedRecursiveResolutions A T₂) S j := by
  induction j with
  | zero =>
    rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T₁ (indexedRecursiveResolutions A T₁) S,
      CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T₂ (indexedRecursiveResolutions A T₂) S]
  | succ n ih =>
    rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T₁ (indexedRecursiveResolutions A T₁) S n,
      CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T₂ (indexedRecursiveResolutions A T₂) S n, ih]
    exact append_recursive_eq_of_dim_le hCoverCenter hinv A T₁ T₂ hdim S hV hS
      (CoordinateCoverResolution.iterateBoundaryResolution hinv T₂ (indexedRecursiveResolutions A T₂) S n) [] 0 n

theorem resolve_coordinate_eq_of_dim_le (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (T₁ T₂ : ResolutionProblem.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T₁ (indexedRecursiveResolutions A T₁) S H =
      CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T₂ (indexedRecursiveResolutions A T₂) S H := by
  rw [CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq hinv T₁ (indexedRecursiveResolutions A T₁) S H,
    CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq hinv T₂ (indexedRecursiveResolutions A T₂) S H,
    iterate_boundary_eq_of_dim_le hCoverCenter hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact append_recursive_eq_of_dim_le hCoverCenter hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem resolve_coordinate_sequence_heq (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → ℕ → S.Resolution3)
    {S₁ S₂ : ResolutionProblem.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc S₁ H₁).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc S₂ H₂).toPrincipalization2.toBlowupSequence2 := by
  subst hS
  have hEqH : H₁ = H₂ := eq_of_heq hH
  subst hEqH
  exact HEq.refl _

def CoverMarkedAdmissibilityDescent (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) : Prop :=
  ∀ (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) (d : BlowupSequenceData T.scheme),
    IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toBlowupSequence d.toBlowupSequence →
      d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary

def CoverProjectionSurjectiveFlat (P : ℕ → Prop) : Prop :=
  ∀ (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T),
    AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid) ∧
      AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)

def RemoveUnitPreservesStandard : Prop :=
  ∀ T : ResolutionProblem.{u}, T.Valid3 → (CoordinateCoverResolution.removeUnitBoundary T).Valid3

def RestoreUnitMarkedAdmissibility : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ d : BlowupSequenceData T.scheme,
    d.MarkedAdmissible T.structureMap2 T.ideal T.mult (CoordinateCoverResolution.removeUnitBoundary T).boundary →
      d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary

theorem marked_descent_of_cover_descent {hinv : IsoTransportAxioms.{u}} {P : ℕ → Prop}
    {A : ℕ → ResolutionAlgorithm.{u}} {B : ResolutionAlgorithm.{u}}
    (hd : CoverDescentHypotheses hinv P A B) : CoverMarkedAdmissibilityDescent hinv P A := by
  intro T h d hpb
  have hm : d.MarkedAdmissible T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
      (CoordinateCoverResolutionEquations.problemCoefficientWeight T) T.boundary := hd.underlying_marked_admissible T h d hpb
  exact ((coefficient_admissibility_order_loci hinv P A B hd T h d).1).mpr hm

theorem projection_properties_of_cover_descent {hinv : IsoTransportAxioms.{u}} {P : ℕ → Prop}
    {A : ℕ → ResolutionAlgorithm.{u}} {B : ResolutionAlgorithm.{u}}
    (hd : CoverDescentHypotheses hinv P A B) : CoverProjectionSurjectiveFlat.{u} P := by
  intro T h
  exact ⟨hd.coefficient_cover_projection_surjective T h, hd.projectionFlat T h⟩

theorem remove_unit_standard_of_cover_descent {hinv : IsoTransportAxioms.{u}} {P : ℕ → Prop}
    {A : ℕ → ResolutionAlgorithm.{u}} {B : ResolutionAlgorithm.{u}}
    (hd : CoverDescentHypotheses hinv P A B) : RemoveUnitPreservesStandard.{u} := by
  intro T hT
  exact hd.preservesStandard T hT

theorem restore_unit_admissible_of_descent {hinv : IsoTransportAxioms.{u}} {P : ℕ → Prop}
    {A : ℕ → ResolutionAlgorithm.{u}} {B : ResolutionAlgorithm.{u}}
    (hd : CoverDescentHypotheses hinv P A B) : RestoreUnitMarkedAdmissibility.{u} := by
  intro T hWitness d hm
  exact hd.idealCondition T hWitness d T.ideal T.mult hm

theorem StageHypotheses2.remove_unit_boundary {P : ℕ → Prop} {T : ResolutionProblem.{u}} (h : StageHypotheses2 P T)
    (htv : RemoveUnitPreservesStandard.{u}) : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.dimProp
  · exact h.order_bound
  · exact h.locusNonempty

theorem exists_descended_algorithm_sequence {hinv : IsoTransportAxioms.{u}} {P : ℕ → Prop}
    {A : ℕ → ResolutionAlgorithm.{u}} (hCoverCenter : CoverCenterHypotheses hinv P A)
    (hdesc : CoverMarkedAdmissibilityDescent hinv P A) (htv : RemoveUnitPreservesStandard.{u}) (htm : RestoreUnitMarkedAdmissibility.{u})
    (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) :
    ∃ d : BlowupSequenceData T.scheme,
      IsSequencePullback
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid)
          (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid hinv
            (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequence d.toBlowupSequence ∧
        (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 = d.toBlowupSequence := by
  obtain ⟨d0, hd0⟩ := hCoverCenter.three_step_transfer (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv)
  obtain ⟨d, hDimWitness⟩ :=
    CoordinateCoverResolutionEquations.descent_some_of_exists_pullback
      (T := CoordinateCoverResolution.removeUnitBoundary T)
      (S := CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid)
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid hinv
        (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T)))
      ⟨d0, hd0⟩
  have hpb : IsSequencePullback
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv).valid hinv
        (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequence d.toBlowupSequence :=
    CoordinateCoverResolutionEquations.sequence_pullback_of_descent_some _ _ hDimWitness
  have hm0 : d.MarkedAdmissible (CoordinateCoverResolution.removeUnitBoundary T).structureMap2 (CoordinateCoverResolution.removeUnitBoundary T).ideal
      (CoordinateCoverResolution.removeUnitBoundary T).mult (CoordinateCoverResolution.removeUnitBoundary T).boundary :=
    hdesc (CoordinateCoverResolution.removeUnitBoundary T) (h.remove_unit_boundary htv) d hpb
  have hm : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [coordinate_cover_algorithm_apply,
    CoordinateCoverResolutionEquations.resolution_eq_of_descent_some hinv T (indexedRecursiveResolutions A T) h.valid h.order_locus_ne_empty
      (h.remove_unit_boundary htv).valid d hDimWitness]
  exact CoordinateCoverResolutionEquations.admissible_resolution_sequence_eq T d hm

theorem transport_cover_descent_pullback (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) {T₁ T₂ : ResolutionProblem.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.Valid3) (hv₂ : T₂.Valid3) (d : BlowupSequenceData T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : BlowupSequence2 Z)
    (hPullbackSeq : ∀ e : BlowupSequenceData T₂.scheme,
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T₂ hv₂)
          (CoordinateCoverResolutionEquations.resolveCoefficientCover T₂ hv₂ hinv (indexedRecursiveResolutions A T₂)).toBlowupSequence e.toBlowupSequence →
        IsSequencePullback ψ e.toBlowupSequence w)
    (hd : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T₁ hv₁)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T₁ hv₁ hinv (indexedRecursiveResolutions A T₁)).toBlowupSequence d.toBlowupSequence) :
    IsSequencePullback (eqToHom (congrArg ResolutionProblem.scheme hT) ≫ ψ) d.toBlowupSequence w := by
  cases hT
  have h : IsSequencePullback ψ d.toBlowupSequence w := hPullbackSeq d hd
  refine h.congr_morphism ?_
  simp

end CoordinateCoverStage

end SchemeGeometry

end
