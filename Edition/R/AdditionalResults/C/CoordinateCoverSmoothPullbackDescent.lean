/- Reading edition
Combines coordinate ideal independence, removal of unit boundary entries, and comparison
on common covers to establish smooth pullback compatibility of coordinate cover
resolutions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.T.TrimmingUnitCentersFunctoriality
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ReindexedStrictTransformPullbacks
import R.AdditionalResults.C.CoordinateCoverResolutionDescentPart2
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem trimmed_pullback_of_lengths_zero {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (ht : t.length = 0) (hs : s.length = 0) :
    isPullbackAfterOmittingEmptyCenters φ t s := by
  refine reindexed_pullback_of_zero_length φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace CoordinateCoverStage

def filterNonunitBoundary {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem filter_nonunit_boundary_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    filterNonunitBoundary ((⊤ : X.IdealSheafData) :: L) = filterNonunitBoundary L := by
  simp [filterNonunitBoundary]

private theorem filter_nonunit_boundary_cons_ne_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    filterNonunitBoundary (D :: L) = D :: filterNonunitBoundary L := by
  simp [filterNonunitBoundary, hD]

theorem filter_comap_filter_nonunit_boundary {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    filterNonunitBoundary (List.map (fun D => D.comap f) (filterNonunitBoundary L)) =
      filterNonunitBoundary (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [filter_nonunit_boundary_cons_top, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [filter_nonunit_boundary_cons_top]
    · rw [filter_nonunit_boundary_cons_ne_top hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', filter_nonunit_boundary_cons_top, filter_nonunit_boundary_cons_top, ih]
      · rw [filter_nonunit_boundary_cons_ne_top hD', filter_nonunit_boundary_cons_ne_top hD', ih]

noncomputable abbrev pullbackWithoutUnitBoundary (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    ResolutionProblem.{u} :=
  (S.pullbackAlong X' (q ≫ S.structureMap2) q).withBoundary
    (filterNonunitBoundary (S.pullbackAlong X' (q ≫ S.structureMap2) q).boundary)

def CoordinateResolutionSmoothPullback (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) : Prop :=
  ∀ (hCoverHyp : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothCase : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hResPullback : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hResSmooth2 : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : ResolutionAlgorithm.{u}, (∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B) →
      BoundaryIndexShiftCompatibility P A →
      ∀ T T' : ResolutionProblem.{u}, P T.dim → P T'.dim →
        ∀ S : ResolutionProblem.{u}, S.Valid3 →
          (∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
                IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H) →
            IsSimpleNormalCrossings S.structureMap2 [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (pullbackWithoutUnitBoundary S q).Valid3 →
              (pullbackWithoutUnitBoundary S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (pullbackWithoutUnitBoundary S q).structureMap2],
                  IsAdaptedHypersurface (pullbackWithoutUnitBoundary S q).base
                    (pullbackWithoutUnitBoundary S q).structureMap2 (pullbackWithoutUnitBoundary S q).ideal
                    (pullbackWithoutUnitBoundary S q).mult (H.comap q)) →
              IsSimpleNormalCrossings (pullbackWithoutUnitBoundary S q).structureMap2 [H.comap q] →
              isPullbackAfterOmittingEmptyCenters q
                (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T' (indexedRecursiveResolutions A T') (pullbackWithoutUnitBoundary S q)
                  (H.comap q)).toPrincipalization2.toBlowupSequence2
                (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (indexedRecursiveResolutions A T) S H).toPrincipalization2.toBlowupSequence2

def EmptyOrderLocusPullback (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) : Prop :=
  ∀ T : ResolutionProblem.{u}, StageHypotheses2 P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : BlowupSequence2 Y),
      t.length = 0 →
      orderLocus (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      isPullbackAfterOmittingEmptyCenters g t (coordinateCoverAlgorithm hinv A T).toBlowupSequence2

noncomputable abbrev pullbackWithFilteredBoundary (T : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (structMap4 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : ResolutionProblem.{u} :=
  ((CoordinateCoverResolution.removeUnitBoundary T).pullbackAlong Y structMap4 h).withBoundary (filterNonunitBoundary E')

theorem coordinate_ideal_sequence_iso
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (hAdmissible19 : BoundaryIndexShiftCompatibility P A)
    (hResolution : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (T : ResolutionProblem.{u}) (hP : P T.dim)
    (S : ResolutionProblem.{u}) (hWitness : S.Valid3)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    (hBaseChange20 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H')
    (hPullbackHyp : IsSimpleNormalCrossings S.structureMap2 [H']) :
    (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (indexedRecursiveResolutions A T) S H).toPrincipalization2.toBlowupSequence2.IsSequenceIso
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (indexedRecursiveResolutions A T) S H').toPrincipalization2.toBlowupSequence2 := by
  have hSmoothId : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have hFlatId : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have hSurjId : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have hLFT : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2 := hWitness.locallyOfFiniteType
  have hpb : CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme) = S := by
    simp [CoordinateCoverRecursion.pullbackProblem, ResolutionProblem.pullbackAlong]
  have hPullStandard : (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).Valid3 := by rw [hpb]; exact hWitness
  have hPullDim : (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have hFinTypeAll2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).structureMap2],
      IsAdaptedHypersurface (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).base
        (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).structureMap2
        (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).ideal
        (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).mult H := by
    intro inst
    exact adapted_hypersurface_of_heq hpb inst hLFT H H HEq.rfl (@hH hLFT)
  have hPullProp : IsSimpleNormalCrossings (CoordinateCoverRecursion.pullbackProblem S (𝟙 S.scheme)).structureMap2 [H] :=
    snc_of_boundary_heq hpb [H] [H] HEq.rfl hHCompat
  have hA := CoordinateResolutionPullback.coordinate_resolution_smooth_pullback hResolution hSmoothEtale hContainment3 hSmoothPullback hinv P hmono A B hspec
    T hP S hWitness hSplit23 hdim H hH hHCompat (𝟙 S.scheme) hPullStandard hPullDim H hFinTypeAll2 hPullProp
  have hB := CoordinateResolutionPullback.coordinate_resolution_smooth_pullback hResolution hSmoothEtale hContainment3 hSmoothPullback hinv P hmono A B hspec
    T hP S hWitness hSplit23 hdim H' hBaseChange20 hPullbackHyp (𝟙 S.scheme) hPullStandard hPullDim H hFinTypeAll2 hPullProp
  exact hA.descend5 hB (BlowupSequence2.sequenceIso_refl _)

private theorem map_comap_map_comap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem remove_unit_boundary_eq_filter (T : ResolutionProblem.{u}) :
    (CoordinateCoverResolution.removeUnitBoundary T).boundary = filterNonunitBoundary T.boundary := by
  rw [CoordinateCoverResolution.removeUnitBoundary_boundary]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem filter_nonunit_eq_of_boundary_equiv {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : ResolutionProblem.BoundaryEquiv L L') : filterNonunitBoundary L = filterNonunitBoundary L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : filterNonunitBoundary L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = filterNonunitBoundary L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem filter_comap_eq_of_filter_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : filterNonunitBoundary L = filterNonunitBoundary L') :
    filterNonunitBoundary (List.map (fun D => D.comap g) L)
      = filterNonunitBoundary (List.map (fun D => D.comap g) L') := by
  rw [← filter_comap_filter_nonunit_boundary g L, ← filter_comap_filter_nonunit_boundary g L', hL]

private theorem resolution_problem_mk_congr {k : Type u} [instField10 : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := instField10, scheme := Z, structureMap2 := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : ResolutionProblem.{u}) =
      { base := k, instField := instField10, scheme := Z, structureMap2 := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem coefficient_cover_pullbacks_eq (T : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (structMap4 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structureMap2 = structMap4)
    (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y structMap4 h).boundary E')
    (hStandard2 : (CoordinateCoverResolution.removeUnitBoundary T).Valid3)
    (hTransformedStandard : (pullbackWithFilteredBoundary T structMap4 h E').Valid3)
    [AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))] :
    pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard)
        (Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) =
      pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
        (Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) := by
  subst hq
  have hPullbackFst :
      Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
      = Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 := Limits.pullback.condition
  have hPullbackFstEq :
      (Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard) ≫ h
      = Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 :=
    (Category.assoc _ _ _).trans hPullbackFst
  have hti : CoordinateCoverResolutionEquations.problemCoefficientIdeal (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard
      = (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap h := by
    have : AlgebraicGeometry.Smooth T.structureMap2 := hStandard2.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hStandard2.locallyOfFiniteType
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structureMap2) := hTransformedStandard.locallyOfFiniteType
    exact coefficientIdeal_comap_smooth T.base T.structureMap2 h T.ideal T.mult
  have hCompStruct := congrArg (fun φ => φ ≫ T.structureMap2) hPullbackFstEq
  have hSmooth31 :
      Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫
          (h ≫ T.structureMap2))
      = Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 ≫ T.structureMap2) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (hCompStruct.trans (Category.assoc _ _ _)))
  have hComapEq := congrArg (fun J => (J.comap
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard)).comap
      (Limits.pullback.fst
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))) hti
  have hComapComap :
      (((CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap h).comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard)).comap
        (Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
      = (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap
        (Limits.pullback.fst
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
      (Scheme.IdealSheafData.comap_comp
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) _ _).symm
  have hCoeffComap := congrArg
      (fun φ => (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap φ) hPullbackFst
  have hCoeffComap2 :
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap
          (Limits.pullback.snd
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
            CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
      = ((CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)).comap
        (Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) :=
    Scheme.IdealSheafData.comap_comp
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) _ _
  have hCoeffIdealComap :
      ((CoordinateCoverResolutionEquations.problemCoefficientIdeal (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard).comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard)).comap
        (Limits.pullback.fst
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
      = ((CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)).comap
        (Limits.pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) :=
    hComapEq.trans (hComapComap.trans (hCoeffComap.trans hCoeffComap2))
  have hFilterEq : filterNonunitBoundary E' = filterNonunitBoundary (List.map (fun D => D.comap h) T.boundary) :=
    (filter_nonunit_eq_of_boundary_equiv hE).symm
  have hMapComap :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
        (List.map (fun D => D.comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
          (filterNonunitBoundary E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
            CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
          (filterNonunitBoundary E') := map_comap_map_comap _ _ _
  have hb :
      filterNonunitBoundary (List.map (fun D => D.comap
          (Limits.pullback.fst
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
        (List.map (fun D => D.comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
          (filterNonunitBoundary E')))
      = filterNonunitBoundary (List.map (fun D => D.comap
          (Limits.pullback.snd
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
        (List.map (fun D => D.comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
          (CoordinateCoverResolution.removeUnitBoundary T).boundary)) :=
    calc filterNonunitBoundary (List.map (fun D => D.comap
          (Limits.pullback.fst
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
        (List.map (fun D => D.comap
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
          (filterNonunitBoundary E')))
        = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.fst
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
            (filterNonunitBoundary E')) := congrArg filterNonunitBoundary hMapComap
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.fst
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
            E') := filter_comap_filter_nonunit_boundary _ _
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.fst
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard))
            (List.map (fun D => D.comap h) T.boundary)) := filter_comap_eq_of_filter_eq _ hFilterEq
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard) ≫ h))
            T.boundary) := congrArg filterNonunitBoundary (map_comap_map_comap _ h _)
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.snd
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
            T.boundary) :=
          congrArg (fun φ => filterNonunitBoundary (List.map (fun D => D.comap φ) T.boundary)) hPullbackFstEq
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.snd
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
            (filterNonunitBoundary T.boundary)) := (filter_comap_filter_nonunit_boundary _ _).symm
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.snd
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
            (CoordinateCoverResolution.removeUnitBoundary T).boundary) :=
          congrArg (fun L => filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.snd
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
                (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
              CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) L))
            (remove_unit_boundary_eq_filter T).symm
      _ = filterNonunitBoundary (List.map (fun D => D.comap
            (Limits.pullback.snd
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T (h ≫ T.structureMap2) h E') hTransformedStandard ≫ h)
              (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)))
          (List.map (fun D => D.comap
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
            (CoordinateCoverResolution.removeUnitBoundary T).boundary)) :=
          congrArg filterNonunitBoundary (map_comap_map_comap _ _ _).symm
  exact resolution_problem_mk_congr hSmooth31 hCoeffIdealComap rfl hb

private theorem filter_eq_filter_nonunit_boundary {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = filterNonunitBoundary L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun hNeTop => hNeTop rfl)
      rw [filter_nonunit_boundary_cons_top]
      simp [hpf, ih]
    · have hpD : p D = true := (hp D).2 hD
      rw [filter_nonunit_boundary_cons_ne_top hD]
      simp [hpD, ih]

private theorem remove_unit_eq_with_filtered_boundary (S : ResolutionProblem.{u}) :
    CoordinateCoverResolution.removeUnitBoundary S = S.withBoundary (filterNonunitBoundary S.boundary) := by
  rw [CoordinateCoverResolution.removeUnitBoundary_eq]
  exact congrArg S.withBoundary
    (filter_eq_filter_nonunit_boundary _ (fun D => by simp) S.boundary)

private theorem ne_top_of_mem_filter_nonunit {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ filterNonunitBoundary L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [filterNonunitBoundary] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [filter_nonunit_boundary_cons_top] at hD
      exact ih D hD
    · rw [filter_nonunit_boundary_cons_ne_top hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem coefficient_pullback_of_eq_heq (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) {S₁ S₂ : ResolutionProblem.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.Valid3) (hv₂ : S₂.Valid3) (e₁ : BlowupSequenceData S₁.scheme) (e₂ : BlowupSequenceData S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection S₁ hv₁)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover S₁ hv₁ hinv (indexedRecursiveResolutions A S₁)).toBlowupSequence e₁.toBlowupSequence) :
    IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection S₂ hv₂)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover S₂ hv₂ hinv (indexedRecursiveResolutions A S₂)).toBlowupSequence e₂.toBlowupSequence := by
  subst hS
  cases hee
  exact hd

private theorem stage_hypotheses_of_eq {P : ℕ → Prop} {S₁ S₂ : ResolutionProblem.{u}}
    (hS : S₁ = S₂) (hy : StageHypotheses2 P S₁) : StageHypotheses2 P S₂ := by
  subst hS
  exact hy

private theorem trimmed_pullback_of_cover_comparison {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : BlowupSequence2 C₁) (t₂ : BlowupSequence2 C₂) (s₁ : BlowupSequence2 X) (s₂ : BlowupSequence2 Y)
    (hd₁ : IsSequencePullback c₁ t₁ s₁) (hd₂ : IsSequencePullback c₂ t₂ s₂)
    (hNe12 : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : BlowupSequence2 (Limits.pullback (c₂ ≫ h) c₁),
      IsSequencePullback (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      IsSequencePullback (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.trimUnitCenters.IsSequenceIso v'.trimUnitCenters) :
    isPullbackAfterOmittingEmptyCenters h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have hFlatFst : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hSurjFst2 : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : IsSequencePullback h (s₁.flatPullback h) s₁ :=
    is_sequence_pullback_flat_pullback s₁ h
  refine (IsSequencePullback.trim_unit_centers hw).of_sequence_iso ?_
  have hu : IsSequencePullback (c₂ ≫ h) (s₁.flatPullback (c₂ ≫ h)) s₁ :=
    is_sequence_pullback_flat_pullback s₁ (c₂ ≫ h)
  have hu' : IsSequencePullback c₂ (s₁.flatPullback (c₂ ≫ h)) (s₁.flatPullback h) :=
    hu.of_comp_flat_pullback
  have hWitness : IsSequencePullback (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.flatPullback (c₂ ≫ h)).flatPullback (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.flatPullback (c₂ ≫ h)) := is_sequence_pullback_flat_pullback _ _
  have hSeqPullback : IsSequencePullback (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.flatPullback (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    is_sequence_pullback_flat_pullback _ _
  have hv1 : IsSequencePullback (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.flatPullback (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    is_sequence_pullback_flat_pullback _ _
  have e1 : IsSequencePullback (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.flatPullback (c₂ ≫ h)).flatPullback (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (hWitness.comp hu).congr_morphism Limits.pullback.condition
  have e2 : IsSequencePullback (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.flatPullback (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have hFlatPullbackEq : ((s₁.flatPullback (c₂ ≫ h)).flatPullback
      (Limits.pullback.fst (c₂ ≫ h) c₁)).IsSequenceIso
      (t₁.flatPullback (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.unique_up_to_iso e2
  have hmid : (s₁.flatPullback (c₂ ≫ h)).trimUnitCenters.IsSequenceIso t₂.trimUnitCenters :=
    IsSequencePullback.descend5 hWitness.trimUnitCenters hSeqPullback.trimUnitCenters
      ((hFlatPullbackEq.trimUnitCenters).trans (hcomp _ _ hSeqPullback hv1).symm)
  have hfin : (s₁.flatPullback h).trimUnitCenters.IsSequenceIso s₂.trimUnitCenters :=
    IsSequencePullback.descend5 hu'.trimUnitCenters hd₂.trimUnitCenters hmid
  exact hfin.trans (BlowupSequence2.trim_iso_of_centers_ne_top s₂
    (fun i hi => hd₂.centers_ne_top_of_pullback hNe12 i hi))

private theorem common_cover_projection_properties {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem filtered_pullback_eq_remove_unit (S : ResolutionProblem.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    pullbackWithoutUnitBoundary S q = CoordinateCoverResolution.removeUnitBoundary (S.pullbackAlong X' (q ≫ S.structureMap2) q) :=
  (remove_unit_eq_with_filtered_boundary (S.pullbackAlong X' (q ≫ S.structureMap2) q)).symm

private theorem boundary_nonunit_of_eq {S₁ S₂ : ResolutionProblem.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem coefficient_cover_boundary_nonunit (S : ResolutionProblem.{u}) (hWitness : S.Valid3)
    [AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (CoordinateCoverResolutionEquations.coefficientCoverProblem S hWitness).boundary, D ≠ ⊤ := by
  refine boundary_nonunit_of_eq (CoefficientCoverGeometry.coefficient_cover_eq_pullback S hWitness).symm ?_
  intro D hD
  have hDMem : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness)) S.boundary := hD
  obtain ⟨D₀, hD0Mem, rfl⟩ := List.mem_map.1 hDMem
  exact (comap_ne_top_iff_of_surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness) D₀).2 (hb D₀ hD0Mem)

private theorem coefficient_cover_order_bound (hResolution : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (horder : WeightedIdealOrderProperties.{u}) (S : ResolutionProblem.{u}) (hWitness : S.Valid3)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : HasMaximalOrder S.ideal S.mult) :
    ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem S hWitness).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem S hWitness).ideal x
        ≤ ((CoordinateCoverResolutionEquations.coefficientCoverProblem S hWitness).mult : ℕ∞) := by
  have hAdapted2 := CoordinateCoverResolutionEquations.coefficient_cover_adapted S hWitness (hResolution.standardGeometry S hWitness hSplit23)
  have hProblemStandard : (CoordinateCoverResolutionEquations.coefficientCoverProblem S hWitness).Valid3 :=
    hResolution.standardCondition S hWitness hSplit23 hAdapted2
  have hSmooth31 : AlgebraicGeometry.Smooth S.structureMap2 := hWitness.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2 := hWitness.locallyOfFiniteType
  have hcz : CharZero S.base := hWitness.charZero
  have hNoetherian : IsNoetherianRing S.base := inferInstance
  have hProjSmooth : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness) :=
    CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection S hWitness
  have hs : 1 ≤ CoordinateCoverResolutionEquations.problemCoefficientWeight S := hProblemStandard.one_le_mult
  have hIdealRel : orderBoundedBy (CoordinateCoverResolutionEquations.problemCoefficientIdeal S hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight S) :=
    horder.order_bound S.base S.scheme S.structureMap2 S.ideal S.mult hWitness.one_le_mult hmax
      (CoordinateCoverResolutionEquations.problemCoefficientWeight S) hs
  have hPointwise17 : ∀ y : ↥S.scheme, orderAt (CoordinateCoverResolutionEquations.problemCoefficientIdeal S hWitness) y
      ≤ ((CoordinateCoverResolutionEquations.problemCoefficientWeight S : ℕ) : ℕ∞) := hIdealRel
  intro x
  show orderAt ((CoordinateCoverResolutionEquations.problemCoefficientIdeal S hWitness).comap (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness)) x
      ≤ ((CoordinateCoverResolutionEquations.problemCoefficientWeight S : ℕ) : ℕ∞)
  rw [order_at_comap_smooth S.base S.structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProjection S hWitness)
    (CoordinateCoverResolutionEquations.problemCoefficientIdeal S hWitness) x]
  exact hPointwise17 _

private theorem common_cover_trimmed_sequence_iso
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hResolution : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hSmoothPullback3 : CoordinateResolutionSmoothPullback hinv P A) (htv : RemoveUnitPreservesStandard.{u})
    (S₁ S₂ : ResolutionProblem.{u}) (hv₁ : S₁.Valid3) (hv₂ : S₂.Valid3)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (hOrderCOne : ∀ x : ↥S₁.scheme, orderAt S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (hTransPointwise : ∀ x : ↥S₂.scheme, orderAt S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (hNonemptyLeft : (orderLocus S₁.ideal S₁.mult).Nonempty)
    (hNonemptyRight : (orderLocus S₂.ideal S₂.mult).Nonempty)
    (hNormBound26 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (hBoundaryRight : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (hSurjLeft : AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection S₁ hv₁))
    (hSurjRight : AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection S₂ hv₂))
    (hResStd : ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).ideal x
        ≤ ((CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).mult : ℕ∞))
    (hResTrans : ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).ideal x
        ≤ ((CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).scheme)
    (π₂ : Q ⟶ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).scheme)
    (hSmoothLeft : AlgebraicGeometry.Smooth π₁) (hSmoothRight : AlgebraicGeometry.Smooth π₂)
    (hBlowAux : pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂
      = pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2))
    (hdim : (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : BlowupSequence2 Q)
    (hPullbackSeq2 : IsSequencePullback π₂ v
      (CoordinateCoverResolutionEquations.resolveCoefficientCover S₂ hv₂ hinv (indexedRecursiveResolutions A S₂)).toBlowupSequence)
    (hvv' : IsSequencePullback π₁ v'
      (CoordinateCoverResolutionEquations.resolveCoefficientCover S₁ hv₁ hinv (indexedRecursiveResolutions A S₁)).toBlowupSequence) :
    v.trimUnitCenters.IsSequenceIso v'.trimUnitCenters := by
  have := hqc
  have := hSurjLeft
  have := hSurjRight
  have := hSmoothLeft
  have := hSmoothRight
  have hAdapted := CoordinateCoverResolutionEquations.coefficient_cover_adapted S₁ hv₁ (hResolution.standardGeometry S₁ hv₁ hOrderCOne)
  have hResRight2 := CoordinateCoverResolutionEquations.coefficient_cover_adapted S₂ hv₂ (hResolution.standardGeometry S₂ hv₂ hTransPointwise)
  have hStdLeft : (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).Valid3 :=
    hResolution.standardCondition S₁ hv₁ hOrderCOne hAdapted
  have hStdRight : (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).Valid3 :=
    hResolution.standardCondition S₂ hv₂ hTransPointwise hResRight2
  have : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2 := hStdLeft.smooth
  have : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2 := hStdRight.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2 := hStdLeft.locallyOfFiniteType
  have : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2 := hStdRight.locallyOfFiniteType
  have : CharZero (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).base := hStdLeft.charZero
  have : CharZero (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).base := hStdRight.charZero
  have hm₁ : 1 ≤ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).mult := hStdLeft.one_le_mult
  have hm₂ : 1 ≤ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).mult := hStdRight.one_le_mult
  have hDimLeft : (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).dim ≤ S₁.dim :=
    hResolution.coefficient_cover_dim_le S₁ hv₁
  have hDimRight : (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).dim ≤ S₂.dim :=
    hResolution.coefficient_cover_dim_le S₂ hv₂
  have hFinTypeAll3 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2],
      IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).base
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).ideal
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).mult
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁) := by
    intro _inst
    exact hResolution.standardCompatibility S₁ hv₁ hAdapted
  have hFinTypeAll4 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2],
      IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).base
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).ideal
        (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).mult
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂) := by
    intro _inst
    exact hResolution.standardCompatibility S₂ hv₂ hResRight2
  have hPropLeft : IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁] := hResolution.standardBound S₁ hv₁ hAdapted
  have hPropRight : IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂] := hResolution.standardBound S₂ hv₂ hResRight2
  have hBdryLeft : ∀ D ∈ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).boundary, D ≠ ⊤ :=
    coefficient_cover_boundary_nonunit S₁ hv₁ hNormBound26
  have hBdryRight : ∀ D ∈ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).boundary, D ≠ ⊤ :=
    coefficient_cover_boundary_nonunit S₂ hv₂ hBoundaryRight
  have hBlowupEq : ((CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).pullbackAlong Q
      (π₁ ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2) π₁).Valid3 :=
    hSmoothEtale.pullbackCompat (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) hStdLeft Q
      (π₁ ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2) π₁ rfl
  have hStandardFirst : (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).Valid3 := by
    rw [filtered_pullback_eq_remove_unit]
    exact htv _ hBlowupEq
  have hStandardSecond : (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).Valid3 := by
    rw [hBlowAux]
    exact hStandardFirst
  have hPullDimRight : (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [hBlowAux]
    exact hdim
  have hPullPointwise : ∀ x : ↥(pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).scheme,
      orderAt (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).ideal x
        ≤ ((pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => CoordinateResolutionPullback.order_bound_smooth_pullback (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁ hStdLeft hResStd x
  have hFinTypeAll : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2],
      IsAdaptedHypersurface (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).base
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).ideal
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).mult
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2) := inst
    exact hSmoothPullback (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).base
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).scheme (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2
      Q π₁ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).ideal (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).mult
      hm₁ (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁) hFinTypeAll3
  have hFinTypeAll6 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).structureMap2],
      IsAdaptedHypersurface (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).base
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).structureMap2
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).ideal
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).mult
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2) := inst
    exact hSmoothPullback (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).base
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).scheme (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2
      Q π₂ (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).ideal (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).mult
      hm₂ (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂) hFinTypeAll4
  have hStructFirst : IsSimpleNormalCrossings (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁).comap π₁] :=
    snc_singleton_of_smooth_pullback (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁).structureMap2 π₁
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁) hPropLeft
  have hPullPropRight : IsSimpleNormalCrossings (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).structureMap2
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂] :=
    snc_singleton_of_smooth_pullback (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂).structureMap2 π₂
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂) hPropRight
  have hA : isPullbackAfterOmittingEmptyCenters π₁
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁).comap π₁)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolutionEquations.resolveCoefficientCover S₁ hv₁ hinv (indexedRecursiveResolutions A S₁)).toBlowupSequence :=
    hSmoothPullback3 hResolution hSmoothEtale hContainment3 hSmoothPullback hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) hStdLeft hResStd hDimLeft
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁) hFinTypeAll3 hPropLeft hBdryLeft π₁ hStandardFirst hdim hFinTypeAll hStructFirst
  have hB : isPullbackAfterOmittingEmptyCenters π₂
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolutionEquations.resolveCoefficientCover S₂ hv₂ hinv (indexedRecursiveResolutions A S₂)).toBlowupSequence :=
    hSmoothPullback3 hResolution hSmoothEtale hContainment3 hSmoothPullback hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) hStdRight hResTrans hDimRight
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂) hFinTypeAll4 hPropRight hBdryRight π₂ hStandardSecond hPullDimRight hFinTypeAll6 hPullPropRight
  have hu : (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)).toPrincipalization2.toBlowupSequence2
      = (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)).toPrincipalization2.toBlowupSequence2 :=
    eq_of_heq (resolve_coordinate_sequence_heq hinv S₂ (indexedRecursiveResolutions A S₂) hBlowAux
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂) HEq.rfl)
  have hStructFirst2 : IsSimpleNormalCrossings (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂] :=
    snc_of_boundary_heq hBlowAux.symm
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂]
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂] HEq.rfl hPullPropRight
  have hFinTypeAll5 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2],
      IsAdaptedHypersurface (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).base
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).structureMap2
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).ideal
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁).mult
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂) := by
    intro inst
    have hLFT : AlgebraicGeometry.LocallyOfFiniteType
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₂ hv₂) π₂).structureMap2 := by
      rw [hBlowAux]
      exact inst
    exact adapted_hypersurface_of_heq hBlowAux.symm inst hLFT
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂) HEq.rfl (@hFinTypeAll6 hLFT)
  have hmid : (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)).toPrincipalization2.toBlowupSequence2.IsSequenceIso
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv S₂ (indexedRecursiveResolutions A S₂)
        (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁)
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁).comap π₁)).toPrincipalization2.toBlowupSequence2 :=
    coordinate_ideal_sequence_iso hinv P hmono A B hspec hshift hResolution
      hSmoothEtale hContainment3 hSmoothPullback
      S₂ hP₂ (pullbackWithoutUnitBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem S₁ hv₁) π₁) hStandardFirst hPullPointwise hdim
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₂ hv₂).comap π₂)
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal S₁ hv₁).comap π₁)
      hFinTypeAll5 hStructFirst2 hFinTypeAll hStructFirst
  have e₂ := isPullbackAfterOmittingEmptyCenters.unique_up_to_iso2 hPullbackSeq2.trim_unit_centers hB
  have e₁ := isPullbackAfterOmittingEmptyCenters.unique_up_to_iso2 hvv'.trim_unit_centers hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem coordinate_cover_smooth_pullback
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hResolution : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hSmoothPullback3 : CoordinateResolutionSmoothPullback hinv P A) (hInvariantStep : EmptyOrderLocusPullback hinv P A)
    (hCoverCenter2 : CoverCenterHypotheses hinv P A) (hCoverCompat2 : CoverMarkedAdmissibilityDescent hinv P A)
    (hff : CoverProjectionSurjectiveFlat.{u} P) (htv : RemoveUnitPreservesStandard.{u}) (htm : RestoreUnitMarkedAdmissibility.{u})
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hP : P T.dim)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (structMap4 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.structureMap2 = structMap4)
    (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y structMap4 h).boundary E')
    (hv' : ((T.pullbackAlong Y structMap4 h).withBoundary E').Valid3)
    (hP' : P ((T.pullbackAlong Y structMap4 h).withBoundary E').dim)
    (hStandard2 : (CoordinateCoverResolution.removeUnitBoundary T).Valid3)
    (hTransformedStandard : (pullbackWithFilteredBoundary T structMap4 h E').Valid3)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hStandard2).structureMap2))
    (hPullbackProp2 : schemeDimNat
        (Limits.pullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) ≤
      (T.pullbackAlong Y structMap4 h).dim) :
    isPullbackAfterOmittingEmptyCenters h
      (coordinateCoverAlgorithm hinv A ((T.pullbackAlong Y structMap4 h).withBoundary E')).toBlowupSequence2
      (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have horder : WeightedIdealOrderProperties.{u} :=
    hResolution.transformFormula.weighted_ideal_order_properties
  have hTransPointwise : ∀ x : ↥((T.pullbackAlong Y structMap4 h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y structMap4 h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y structMap4 h).withBoundary E').mult : ℕ) : ℕ∞) :=
    fun x => CoordinateResolutionPullback.order_bound_smooth_pullback T h hWitness hSplit23 x
  by_cases hAbsurd : orderLocus (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have hLenZero :
        (coordinateCoverAlgorithm hinv A ((T.pullbackAlong Y structMap4 h).withBoundary E')).toBlowupSequence2.length = 0 :=
      cover_length_zero_of_empty_order_locus hinv P A _ hv' hP' hTransPointwise hAbsurd
    by_cases hEmpty3 : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact trimmed_pullback_of_lengths_zero h _ _ hLenZero
        (cover_length_zero_of_empty_order_locus hinv P A T hWitness hP hSplit23 hEmpty3)
    · exact hInvariantStep T ⟨hP, hSplit23, Set.nonempty_iff_ne_empty.mpr hEmpty3, hWitness⟩ h _ hLenZero hAbsurd
  · have hTransNonempty : (orderLocus (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hAbsurd
    have hNonempty7 : (orderLocus T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hCond
      exact hAbsurd (smooth_comap_order_locus_empty T hWitness h hCond)
    have hStageHyp : StageHypotheses2 P T := ⟨hP, hSplit23, hNonempty7, hWitness⟩
    have hTransStageHyp : StageHypotheses2 P ((T.pullbackAlong Y structMap4 h).withBoundary E') := ⟨hP', hTransPointwise, hTransNonempty, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := exists_descended_algorithm_sequence hCoverCenter2 hCoverCompat2 htv htm T hStageHyp
    obtain ⟨d₂, hd₂, he₂⟩ := exists_descended_algorithm_sequence hCoverCenter2 hCoverCompat2 htv htm
      ((T.pullbackAlong Y structMap4 h).withBoundary E') hTransStageHyp
    have hTransEq : CoordinateCoverResolution.removeUnitBoundary ((T.pullbackAlong Y structMap4 h).withBoundary E')
        = pullbackWithFilteredBoundary T structMap4 h E' :=
      (remove_unit_eq_with_filtered_boundary ((T.pullbackAlong Y structMap4 h).withBoundary E')).trans rfl
    have hStdStageHyp : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := hStageHyp.remove_unit_boundary htv
    have hBlowStageHyp : StageHypotheses2 P (pullbackWithFilteredBoundary T structMap4 h E') :=
      stage_hypotheses_of_eq hTransEq (hTransStageHyp.remove_unit_boundary htv)
    have hProjPullback : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 hinv
          (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequence d₁.toBlowupSequence := hd₁
    have hProjPullbackStep : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard hinv
          (indexedRecursiveResolutions A (pullbackWithFilteredBoundary T structMap4 h E'))).toBlowupSequence d₂.toBlowupSequence :=
      coefficient_pullback_of_eq_heq hinv A hTransEq ((hTransStageHyp.remove_unit_boundary htv).valid) hTransformedStandard d₂ d₂
        HEq.rfl hd₂
    have hFlatStd : AlgebraicGeometry.Flat
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) :=
      (hff (CoordinateCoverResolution.removeUnitBoundary T) hStdStageHyp).2
    have hProjSurj : AlgebraicGeometry.Surjective
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) :=
      (hff (CoordinateCoverResolution.removeUnitBoundary T) hStdStageHyp).1
    have hFlatTrans : AlgebraicGeometry.Flat
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard) :=
      (hff (pullbackWithFilteredBoundary T structMap4 h E') hBlowStageHyp).2
    have hProjSurjStep : AlgebraicGeometry.Surjective
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard) :=
      (hff (pullbackWithFilteredBoundary T structMap4 h E') hBlowStageHyp).1
    have hNe12 : ∀ i, i < (CoordinateCoverResolutionEquations.resolveCoefficientCover (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard hinv
          (indexedRecursiveResolutions A (pullbackWithFilteredBoundary T structMap4 h E'))).toBlowupSequence.length →
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard hinv
          (indexedRecursiveResolutions A (pullbackWithFilteredBoundary T structMap4 h E'))).toBlowupSequence.center i ≠ ⊤ :=
      fun i hi => hCoverCenter2.center_ne_top (pullbackWithFilteredBoundary T structMap4 h E') hBlowStageHyp i hi
    have hSmoothStd : AlgebraicGeometry.Smooth
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2) :=
      CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection _ hStandard2
    have hSmoothTrans : AlgebraicGeometry.Smooth
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard) :=
      CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection _ hTransformedStandard
    have hSmoothAux3 := @common_cover_projection_properties T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard)
      hSmoothStd hSmoothTrans hProjSurj
    have hBoundaryNeTop : ∀ D ∈ (CoordinateCoverResolution.removeUnitBoundary T).boundary, D ≠ ⊤ :=
      boundary_nonunit_of_eq (remove_unit_eq_with_filtered_boundary T).symm
        (fun D hD => ne_top_of_mem_filter_nonunit T.boundary D hD)
    have hBoundaryNeTopStep : ∀ D ∈ (pullbackWithFilteredBoundary T structMap4 h E').boundary, D ≠ ⊤ :=
      fun D hD => ne_top_of_mem_filter_nonunit E' D hD
    have hMaxOrder : HasMaximalOrder (CoordinateCoverResolution.removeUnitBoundary T).ideal (CoordinateCoverResolution.removeUnitBoundary T).mult :=
      ⟨hStdStageHyp.order_bound, hStdStageHyp.locusNonempty⟩
    have hMaxOrderStep : HasMaximalOrder (pullbackWithFilteredBoundary T structMap4 h E').ideal
        (pullbackWithFilteredBoundary T structMap4 h E').mult :=
      ⟨hBlowStageHyp.order_bound, hBlowStageHyp.locusNonempty⟩
    have hResStd := coefficient_cover_order_bound hResolution horder (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 hSplit23 hMaxOrder
    have hResTrans := coefficient_cover_order_bound hResolution horder (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard
      hTransPointwise hMaxOrderStep
    have hBlowAux := @coefficient_cover_pullbacks_eq T Y structMap4 h ‹AlgebraicGeometry.Smooth h› hq E' hE
      hStandard2 hTransformedStandard hProjSurjStep hSmoothAux3.2.2
    rw [he₁, he₂]
    refine trimmed_pullback_of_cover_comparison h
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard)
      hFlatStd hProjSurj hFlatTrans hProjSurjStep
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hStandard2 hinv
        (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequence
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard hinv
        (indexedRecursiveResolutions A (pullbackWithFilteredBoundary T structMap4 h E'))).toBlowupSequence
      d₁.toBlowupSequence d₂.toBlowupSequence hProjPullback hProjPullbackStep hNe12 ?_
    intro v v' hPullbackSeq2 hvv'
    exact common_cover_trimmed_sequence_iso hinv P hmono A B hspec hshift hResolution hSmoothEtale hContainment3 hSmoothPullback hSmoothPullback3 htv
      (CoordinateCoverResolution.removeUnitBoundary T) (pullbackWithFilteredBoundary T structMap4 h E') hStandard2 hTransformedStandard hP hP'
      hSplit23 hTransPointwise hStdStageHyp.locusNonempty hBlowStageHyp.locusNonempty hBoundaryNeTop hBoundaryNeTopStep
      hProjSurj hProjSurjStep hResStd hResTrans
      (Limits.pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
      (Limits.pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (pullbackWithFilteredBoundary T structMap4 h E') hTransformedStandard ≫ h)
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
      hSmoothAux3.2.1 hSmoothAux3.1 hBlowAux hqc hPullbackProp2 v v' hPullbackSeq2 hvv'

end CoordinateCoverStage

end SchemeGeometry

end
