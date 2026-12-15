/- Reading edition
Combines compatibility of recursive resolutions with adapted hypersurface comparisons to
descend the coefficient cover blowup sequence to the original scheme.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequences
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.CoefficientCoverCoordinateHypersurface
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def AdaptedHypersurfaceEtalePullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    IsAdaptedHypersurface k p A μ H →
      IsAdaptedHypersurface k (q ≫ p) (A.comap q) μ (H.comap q)

namespace CoordinateCoverDescent

private theorem property_self_pullback_fst {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem property_self_pullback_snd {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem property_comp_of_stable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem boundary_comap_eq_of_comp_eq {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem coordinate_resolution_heq (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → ℕ → S.Resolution3)
    {S₁ S₂ : ResolutionProblem.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc S₁ H₁).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc S₂ H₂).toPrincipalization2.toBlowupSequence2 := by
  subst hS
  have hHEq : H₁ = H₂ := eq_of_heq hH
  subst hHEq
  rfl

private theorem smooth_comap_boundary_snc (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (S' : ResolutionProblem.{u})
    (hV : S'.Valid3) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.structureMap2)) :
    IsSimpleNormalCrossings (f ≫ S'.structureMap2)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := hSmoothEtale.pullbackCompat S' hV Y (f ≫ S'.structureMap2) f rfl
  have hs : (S'.pullbackAlong Y (f ≫ S'.structureMap2) f).structureMap2 = f ≫ S'.structureMap2 :=
    ResolutionProblem.pullback_along_structure_map S' Y (f ≫ S'.structureMap2) f
  have hb : (S'.pullbackAlong Y (f ≫ S'.structureMap2) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    ResolutionProblem.pullback_along_boundary S' Y (f ≫ S'.structureMap2) f
  have hPullback := hpb.hChart8
  rw [hs, hb] at hPullback
  exact hPullback

private theorem coordinate_resolution_pullback (hCoverCenter : CoverCenterHypotheses.{u})
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hPenultEq : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u}) (hPairSpec : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) (hStandard7 : S.Valid3)
    (hOrderLe5 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimLe5 : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (hSmooth10 : AlgebraicGeometry.Smooth q) (hFlat7 : AlgebraicGeometry.Flat q)
    (hSurj7 : AlgebraicGeometry.Surjective q) (hEtale6 : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.structureMap2)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.structureMap2)]
    (H' : X'.IdealSheafData)
    (hAdmissibleBound : IsAdaptedHypersurface S.base (q ≫ S.structureMap2) (S.ideal.comap q) S.mult H')
    (hBoundarySpec : IsSimpleNormalCrossings (q ≫ S.structureMap2) [H']) :
    IsSequencePullback q
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
        (CoordinateCoverRecursion.pullbackProblem S q) H').toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 := by
  have := hSmooth10
  have := hFlat7
  have := hSurj7
  have := hEtale6
  have hNoetherian6 : AlgebraicGeometry.IsNoetherian S.scheme := hStandard7.is_noetherian
  have hLocNoetherian : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (CoordinateCoverRecursion.pullbackProblem S q).Valid3 :=
    hSmoothEtale.pullbackCompat S hStandard7 X' (q ≫ S.structureMap2) q rfl
  have hDimLe : (CoordinateCoverRecursion.pullbackProblem S q).dim ≤ T.dim :=
    le_trans (hSmoothEtale.schemeDimNat_le_of_etale X' S.scheme q hStandard7.topologicalKrullDim_lt_top) hDimLe5
  refine CoordinateResolutionPullback.coordinate_resolution_smooth_pullback hCoverCenter hSmoothEtale hPenultEq hPairSpec hinv P hmono A B hspec T hBase73
    S hStandard7 hOrderLe5 hDimLe5 H hH hHCompat q hV' hDimLe H' ?_ ?_
  · intro _inst
    exact hAdmissibleBound
  · exact hBoundarySpec

private theorem exists_coordinate_sequence_descent (hCoverCenter : CoverCenterHypotheses.{u})
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hPenultEq : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u}) (hPairSpec : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) (hStandard7 : S.Valid3)
    (hOrderLe5 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimLe5 : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (hgEtale : AlgebraicGeometry.Etale g) (hSmooth7 : AlgebraicGeometry.Smooth g)
    (hgFlat : AlgebraicGeometry.Flat g) (hgSurj : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.structureMap2 = g ≫ φ)
    (ideal3 : T.scheme.IdealSheafData) (hgi : S.ideal = ideal3.comap g)
    (boundaryBase : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) boundaryBase)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H]) :
    ∃ d : BlowupSequenceData T.scheme,
      IsSequencePullback g
        (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2
        d.toBlowupSequence := by
  classical
  have := hStandard7.charZero
  have := hStandard7.smooth
  have := hStandard7.locallyOfFiniteType
  have := hStandard7.valid6
  have := hgEtale
  have := hSmooth7
  have := hgFlat
  have := hgSurj
  have hNoetherian6 : AlgebraicGeometry.IsNoetherian S.scheme := hStandard7.is_noetherian
  have hNoetherianSpace2 : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have hgQuasiCompact : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hMonoCancel : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.structureMap2 = b ≫ S.structureMap2 := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have hMonoCancel2 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : ideal3.comap (a ≫ g) = ideal3.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have hMonoCancel3 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact boundary_comap_eq_of_comp_eq a b g hab boundaryBase
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      CoordinateCoverRecursion.pullbackProblem S a = CoordinateCoverRecursion.pullbackProblem S b := by
    intro W a b hab
    simp only [CoordinateCoverRecursion.pullbackProblem, ResolutionProblem.pullbackAlong]
    rw [hMonoCancel W a b hab, hMonoCancel2 W a b hab, hMonoCancel3 W a b hab]
  have hFstEtale : AlgebraicGeometry.Etale (pullback.fst g g) :=
    property_self_pullback_fst g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSndEtale : AlgebraicGeometry.Etale (pullback.snd g g) :=
    property_self_pullback_snd g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFstSmooth : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    property_self_pullback_fst g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSmoothSnd : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    property_self_pullback_snd g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFstSurj : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    property_self_pullback_fst g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSurjSnd : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    property_self_pullback_snd g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFstFlat : AlgebraicGeometry.Flat (pullback.fst g g) :=
    property_self_pullback_fst g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSndFlat : AlgebraicGeometry.Flat (pullback.snd g g) :=
    property_self_pullback_snd g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hQcFst : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    property_self_pullback_fst g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hQcSnd : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    property_self_pullback_snd g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hFstSmoothPrime : AlgebraicGeometry.Smooth (pullback.fst g g) := hFstSmooth
  have hSndSmoothPrime : AlgebraicGeometry.Smooth (pullback.snd g g) := hSmoothSnd
  have hFstQuasiCompact : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.structureMap2) :=
    property_comp_of_stable (pullback.fst g g) S.structureMap2
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hSndQuasiCompact2 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.structureMap2) :=
    property_comp_of_stable (pullback.snd g g) S.structureMap2
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hFstFiniteType : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.structureMap2) :=
    property_comp_of_stable (pullback.fst g g) S.structureMap2
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hSndFiniteType : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.structureMap2) :=
    property_comp_of_stable (pullback.snd g g) S.structureMap2
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hCond : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have hStructCond : pullback.snd g g ≫ S.structureMap2 = pullback.fst g g ≫ S.structureMap2 :=
    hMonoCancel (pullback g g) (pullback.snd g g) (pullback.fst g g) hCond
  have hComapEq : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    hMonoCancel2 (pullback g g) (pullback.snd g g) (pullback.fst g g) hCond
  have hProblemEq : CoordinateCoverRecursion.pullbackProblem S (pullback.snd g g)
      = CoordinateCoverRecursion.pullbackProblem S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) hCond
  have hFstProp : IsAdaptedHypersurface S.base (pullback.fst g g ≫ S.structureMap2)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    hPairSpec S.base S.scheme S.structureMap2 (pullback g g) (pullback.fst g g) S.ideal S.mult
      hStandard7.one_le_mult H hH
  have hSndProp : IsAdaptedHypersurface S.base (pullback.snd g g ≫ S.structureMap2)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    adapted_hypersurface_congr S.base hStructCond.symm hComapEq.symm rfl hFstProp
  have hValid : (S.withBoundary [H]).Valid3 :=
    { charZero := hStandard7.charZero
      locallyOfFiniteType := hStandard7.locallyOfFiniteType
      ideal_ne_zero := hStandard7.ideal_ne_zero
      one_le_mult := hStandard7.one_le_mult
      valid6 := hStandard7.valid6
      smooth := hStandard7.smooth
      hChart8 := hHCompat }
  have hPredFst : IsSimpleNormalCrossings (pullback.fst g g ≫ S.structureMap2) [H.comap (pullback.fst g g)] :=
    smooth_comap_boundary_snc hSmoothEtale (S.withBoundary [H]) hValid (pullback.fst g g) hFstSmooth hFstQuasiCompact
  have hSndDescent : IsSimpleNormalCrossings (pullback.snd g g ≫ S.structureMap2) [H.comap (pullback.fst g g)] := by
    rw [hStructCond]
    exact hPredFst
  have hs1 := coordinate_resolution_pullback hCoverCenter hSmoothEtale hPenultEq hPairSpec hinv P hmono A B hspec T hBase73
    S hStandard7 hOrderLe5 hDimLe5 H hH hHCompat (pullback.fst g g) hFstSmooth hFstFlat hFstSurj hFstEtale
    (H.comap (pullback.fst g g)) hFstProp hPredFst
  have hResolve := coordinate_resolution_pullback hCoverCenter hSmoothEtale hPenultEq hPairSpec hinv P hmono A B hspec T hBase73
    S hStandard7 hOrderLe5 hDimLe5 H hH hHCompat (pullback.snd g g) hSmoothSnd hSndFlat hSurjSnd hSndEtale
    (H.comap (pullback.fst g g)) hSndProp hSndDescent
  have hseq : (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
        (CoordinateCoverRecursion.pullbackProblem S (pullback.snd g g))
        (H.comap (pullback.fst g g))).toPrincipalization2.toBlowupSequence2
      = (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
        (CoordinateCoverRecursion.pullbackProblem S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toPrincipalization2.toBlowupSequence2 :=
    eq_of_heq (coordinate_resolution_heq hinv T (fun S' _ i => A i S') hProblemEq
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have hPullbackSnd : IsSequencePullback (pullback.snd g g)
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
        (CoordinateCoverRecursion.pullbackProblem S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 := by
    rw [← hseq]
    exact hResolve
  have hPullbackFst : IsSequencePullback (pullback.fst g g)
      ((CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
          S H).toPrincipalization2.toBlowupSequence2.flatPullback (pullback.fst g g))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 :=
    is_sequence_pullback_flat_pullback _ _
  have hSndResolved : IsSequencePullback (pullback.snd g g)
      ((CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
          S H).toPrincipalization2.toBlowupSequence2.flatPullback (pullback.snd g g))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 :=
    is_sequence_pullback_flat_pullback _ _
  have e1 := hPullbackFst.unique_up_to_iso hs1
  have e2 := hSndResolved.unique_up_to_iso hPullbackSnd
  obtain ⟨s, hs⟩ := exists_sequence_of_pullback_iso g
    (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2
    (e1.trans e2.symm)
  exact ⟨BlowupSequenceData.ofBlowupSequence s, hs.of_target_iso (BlowupSequenceData.to_of_blowup_sequence_iso s).symm⟩

theorem coefficient_cover_sequence_descends
    (hCoverCenter : CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (hPenultEq : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hPairSpec : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) :
    ∃ d : BlowupSequenceData T.scheme,
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence
        d.toBlowupSequence := by
  classical
  obtain ⟨d, hd⟩ :=
    exists_coordinate_sequence_descent hCoverCenter hSmoothEtale hPenultEq hPairSpec hinv P hmono A B hspec
      T h.dimProp
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (BoundarySeparation.coefficient_cover_problem_standard hCoverCenter P T h)
      (BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P T h)
      (hCoverCenter.coefficient_cover_dim_le T h.valid)
      (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (CoordinateCoverResolutionEquations.etale_coefficient_cover_projection T h.valid)
      (CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection T h.valid)
      (CoordinateCoverResolutionEquations.flat_coefficient_cover_projection T h.valid)
      (CoordinateCoverResolutionEquations.coefficient_cover_projection_surjective T h.valid (hCoverCenter.standardGeometry T h.valid h.order_bound))
      T.structureMap2 rfl
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid) rfl
      T.boundary rfl
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
      (by
        intro _inst
        exact BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P T h)
      (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P T h)
  have hcs : CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)
      = CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S')
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← MarkedBlowupSequenceData.toPrincipalization_tower]
  exact hd

end CoordinateCoverDescent

end SchemeGeometry

end
