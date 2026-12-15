/- Reading edition
Computes the coordinate ideal on each summand of the coefficient cover and uses these
restrictions to establish adaptedness and normal crossings under the stated hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CoefficientCoverCoordinateHypersurface
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry.CoefficientCoverCoordinateIdeal

private theorem ideal_map_iInf_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem bijective_app_le_open_image {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem finite_iInf_ideal_affine {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem comap_iinf_of_is_open_immersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    bijective_app_le_open_image f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_ideal_eq_map I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    finite_iInf_ideal_affine J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    finite_iInf_ideal_affine (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, ideal_map_iInf_of_bijective _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem comap_ker_subscheme_open_eq_self {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact SchemeGeometry.comap_ker_subscheme_open_immersion I f

theorem comap_ker_eq_top_of_disjoint {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine SchemeGeometry.comap_eq_top_of_avoids_support f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : ResolutionProblem.{u}) (hWitness : T.Valid3)

instance instClosedImmersionSummandInclusion (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    IsClosedImmersion (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) :=
  SchemeGeometry.is_closed_immersion_sigma_injection
    (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx => CoefficientCoverGeometry.coefficientCoverSummand T hWitness j) i

theorem closed_immersion_summand_inclusion (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    IsClosedImmersion (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) :=
  instClosedImmersionSummandInclusion T hWitness i

theorem quasi_compact_summand_inclusion (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    QuasiCompact (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) :=
  SchemeGeometry.quasi_compact_sigma_injection
    (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx => CoefficientCoverGeometry.coefficientCoverSummand T hWitness j) i

instance instQuasiCompactSummandInclusion (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    QuasiCompact (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) :=
  quasi_compact_summand_inclusion T hWitness i

theorem summand_images_ne_of_ne {i j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx} (hij : i ≠ j)
    (x : ↥(CoefficientCoverGeometry.coefficientCoverSummand T hWitness i)) (y : ↥(CoefficientCoverGeometry.coefficientCoverSummand T hWitness j)) :
    (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i).base x ≠ (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness j).base y := by
  exact SchemeGeometry.sigma_injections_ne_of_ne
    (fun k : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx => CoefficientCoverGeometry.coefficientCoverSummand T hWitness k) hij x y

theorem comap_coordinate_ker_same_summand (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    ((((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i).subschemeι ≫
        CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i).ker).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
      (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i := by
  exact comap_ker_subscheme_open_eq_self (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) _

theorem comap_coordinate_ker_other_summand {i j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx} (hij : i ≠ j) :
    ((((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 j).subschemeι ≫
        CoefficientCoverGeometry.coefficientSummandInclusion T hWitness j).ker).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) = ⊤ := by
  exact comap_ker_eq_top_of_disjoint (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness j)
    (summand_images_ne_of_ne T hWitness hij) _

theorem comap_cover_coordinate_ideal2 (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
      (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i := by
  have key : (⨅ j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 j).subschemeι ≫
        CoefficientCoverGeometry.coefficientSummandInclusion T hWitness j).ker).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
      (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i := by
    rw [comap_iinf_of_is_open_immersion]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (comap_coordinate_ker_same_summand T hWitness i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (comap_coordinate_ker_same_summand T hWitness _).symm
    · rw [comap_coordinate_ker_other_summand T hWitness h.symm]
      exact le_top
  exact key

theorem restrict_cover_coordinate_ideal2 (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    restrictIdeal2 (X := (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness) (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i) =
      ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i).comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv := by
  rw [CoefficientCoverGeometry.restrict_ideal_summand_open T hWitness i (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)]
  exact congrArg
    (fun J : (CoefficientCoverGeometry.coefficientCoverSummand T hWitness i).IdealSheafData =>
      J.comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv)
    (comap_cover_coordinate_ideal2 T hWitness i)

theorem cover_coordinate_ideal_adapted
    [AlgebraicGeometry.LocallyOfFiniteType (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2]
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)) :
    IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).base
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal
      (CoordinateCoverResolutionEquations.problemCoefficientWeight T) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness) :=
  SchemeGeometry.coefficient_cover_coordinate_adapted T hWitness hCompat65 (comap_cover_coordinate_ideal2 T hWitness)

theorem cover_coordinate_normal_crossings_at
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme) :
    HasNormalCrossingsAt (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness] x :=
  SchemeGeometry.coefficient_cover_normal_crossings_at T hWitness hCompat65 (comap_cover_coordinate_ideal2 T hWitness) x

theorem cover_coordinate_singleton_snc
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (hSmooth31 : IsSmoothEffectiveCartierDivisor (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)) :
    IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness] :=
  SchemeGeometry.coefficient_cover_coordinate_snc T hWitness hCompat65 (comap_cover_coordinate_ideal2 T hWitness) hSmooth31

end SchemeGeometry.CoefficientCoverCoordinateIdeal

end
