/- Reading edition
Constructs étale pullbacks of Jacobian charts and uses compatible restrictions to show
that an adapted coefficient cover yields an adapted hypersurface with normal crossings.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem pullback_chart_map_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : EtaleCoordinateChart q U n) :
    (morphismRestrict g U ≫ c.map) ≫ affineSpaceProjection2 k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.map_comp2, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem etale_pullback_chart_map2 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.etale2
  infer_instance

def EtaleCoordinateChart.pullbackEtale {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    EtaleCoordinateChart (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  map_comp2 := pullback_chart_map_comp g c
  etale2 := etale_pullback_chart_map2 g c

@[simp] theorem EtaleCoordinateChart.pullback_etale_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    (EtaleCoordinateChart.pullbackEtale g c).map = morphismRestrict g U ≫ c.map := rfl

def idealPushforwardSup {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem ideal_pushforward_sup_eq_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    idealPushforwardSup f I = pushforwardIdeal f I :=
  le_antisymm (sSup_le fun _ hMem => Scheme.IdealSheafData.le_map_iff_comap_le.mpr hMem)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem cover_coord_ideal_eq_iInf_pushforward (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness =
      ⨅ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
        idealPushforwardSup (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i) := by
  have h : ∀ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      pushforwardIdeal ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ι i)
          ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i) =
        idealPushforwardSup (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i)
          ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i) :=
    fun _ => (ideal_pushforward_sup_eq_pushforward _ _).symm
  show (CoordinateCoverResolutionEquations.coefficientCover T hWitness).coverCoordinateIdeal = _
  unfold CoordinateCoverResolution.CoordinateCoverData.coverCoordinateIdeal
  exact iInf_congr h

theorem cover_coord_ideal_le_pushforward (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness ≤
      idealPushforwardSup (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i) := by
  refine le_trans (le_of_eq (cover_coord_ideal_eq_iInf_pushforward T hWitness)) ?_
  exact iInf_le (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
    idealPushforwardSup (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness j) ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 j)) i

theorem comap_cover_coord_ideal_le_specialized (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) ≤
      (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((cover_coord_ideal_le_pushforward T hWitness i).trans_eq (ideal_pushforward_sup_eq_pushforward _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem range_open_inclusion_subset {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem comap_eq_of_commutative_square2 {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem restrict_cover_coord_ideal_to_summand (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hres : ∀ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
        (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    @restrictIdeal2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness) (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i) =
      ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i).comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv :=
  (CoefficientCoverGeometry.restrict_ideal_summand_open T hWitness i (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)).trans
    (congrArg (fun J : (CoefficientCoverGeometry.coefficientCoverSummand T hWitness i).IdealSheafData =>
      J.comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv) (hres i))

theorem coefficient_cover_coordinate_adapted (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    [AlgebraicGeometry.LocallyOfFiniteType (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2]
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (hres : ∀ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
        (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i) :
    IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).base
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal
      (CoordinateCoverResolutionEquations.problemCoefficientWeight T) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness) := by
  have := hWitness.charZero
  have := hWitness.smooth
  have := hWitness.locallyOfFiniteType
  have hFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2)
  intro x
  obtain ⟨i, hxi⟩ := CoefficientCoverGeometry.exists_coefficient_summand_open T hWitness x
  have hAffineI : AlgebraicGeometry.IsAffine (CoefficientCoverGeometry.coefficientCoverSummand T hWitness i) := hCompat65.hOpensAffine i
  have hAffineOpenI : IsAffineOpen (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i) :=
    isAffineOpen_opensRange (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i)
  refine ⟨CoefficientCoverGeometry.coefficientSummandOpen T hWitness i, hAffineOpenI, hxi, ?_⟩
  have hCompEq7 : CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness =
      ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι :=
    sigma_iota_coproduct T.scheme (CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i
  have hsub : ∀ y : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme,
      y ∈ (↑(CoefficientCoverGeometry.coefficientSummandOpen T hWitness i) :
        Set ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme) →
      (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness).base y ∈
        (↑((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness).base ((CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i).base z) =
        ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι.base z := by
      rw [← hCompEq7]
      rfl
    rw [hz]
    exact range_open_inclusion_subset _ ⟨z, rfl⟩
  rcases hCompat65.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, hPenultEq⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have hyLocus : y ∈ orderLocus
          ((CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness).comap (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness))
          (CoordinateCoverResolutionEquations.problemCoefficientWeight T) := hy
      rw [order_locus_comap_smooth T.base T.structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness)
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)] at hyLocus
      have hBaseLocus : (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness).base y ∈
          orderLocus (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) := hyLocus
      exact (Set.disjoint_left.mp hdisj) hBaseLocus (hsub y hy2)
    · rw [restrict_cover_coord_ideal_to_summand T hWitness hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, CoefficientCoverGeometry.coefficientSummandChart T hWitness i c, j, ?_, ?_⟩
    · rw [restrict_cover_coord_ideal_to_summand T hWitness hres i, hloc]
      exact (CoefficientCoverGeometry.summand_chart_coordinate_ideal T hWitness i c {j}).symm
    · have hCoordLe : c.coordinateIdeal {j} ≤
          (penultimateIdeal T.base T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
            (CoordinateCoverResolutionEquations.problemCoefficientWeight T)).comap
            ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι := hPenultEq
      have hmax : penultimateIdeal (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).base
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.problemCoefficientWeight T) =
          (penultimateIdeal T.base T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
            (CoordinateCoverResolutionEquations.problemCoefficientWeight T)).comap (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
        iterated_deriv_ideal_sheaf_smooth_comap T.base T.structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness)
          (CoordinateCoverResolutionEquations.problemCoefficientWeight T - 1) (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
      have h1 : (CoefficientCoverGeometry.coefficientSummandChart T hWitness i c).coordinateIdeal {j}
          = (c.coordinateIdeal {j}).comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv :=
        CoefficientCoverGeometry.summand_chart_coordinate_ideal T hWitness i c {j}
      have h2 := comap_eq_of_commutative_square2 (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i).ι
        (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness)
        (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι
        (CoefficientCoverGeometry.summand_open_comp_projection T hWitness i)
        (penultimateIdeal T.base T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
          (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
      have h3 : (c.coordinateIdeal {j}).comap (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv ≤
          ((penultimateIdeal T.base T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
            (CoordinateCoverResolutionEquations.problemCoefficientWeight T)).comap
              ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι).comap
            (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv :=
        Scheme.IdealSheafData.comap_mono _ hCoordLe
      show (CoefficientCoverGeometry.coefficientSummandChart T hWitness i c).coordinateIdeal {j} ≤
        restrictIdeal2 (penultimateIdeal (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).base
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
          (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem coefficient_cover_normal_crossings_at (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (hres : ∀ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
        (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i)
    (x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme) :
    HasNormalCrossingsAt (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness] x := by
  obtain ⟨i, hxi⟩ := CoefficientCoverGeometry.exists_coefficient_summand_open T hWitness x
  have h1 := CoefficientCoverGeometry.restrict_ideal_summand_open T hWitness i (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)
  rcases hCompat65.dichotomy i with ⟨hTriv, htop⟩ | ⟨n, c, j, hlocal, hDichot⟩
  · have h2 : ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i)).comap
        (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have hSmooth31 : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2 := by
      have := CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection T hWitness
      have := hWitness.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      exists_affine_jacobian_chart_inside (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2 x
        (CoefficientCoverGeometry.coefficientSummandOpen T hWitness i) hxi
    have hRestrictTop : restrictIdeal2 (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness) U = ⊤ := by
      apply restrict_ideal_top_of_le <;> assumption
    refine normal_crossings_at_of_chart ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t hMem150 _hst
      simp at hMem150
    · intro r hr hrAux6
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact hRestrictTop
    · intro r _hr t hMem150
      simp at hMem150
  · have h2 : ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i)).comap
        (CoefficientCoverGeometry.coefficientSummandIso T hWitness i).inv = (CoefficientCoverGeometry.coefficientSummandChart T hWitness i c).coordinateIdeal {j} := by
      rw [hres i, hlocal, CoefficientCoverGeometry.summand_chart_coordinate_ideal]
    have key := h1.trans h2
    refine normal_crossings_at_of_chart
      ⟨CoefficientCoverGeometry.coefficientSummandOpen T hWitness i, hxi, n, CoefficientCoverGeometry.coefficientSummandChart T hWitness i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t ht2 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t hMem150
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj hMem150
      exact key

theorem coefficient_cover_coordinate_snc (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (hres : ∀ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx,
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness).comap (CoefficientCoverGeometry.coefficientSummandInclusion T hWitness i) =
        (CoordinateCoverResolutionEquations.coefficientCover T hWitness).ideals3 i)
    (hSmooth31 : IsSmoothEffectiveCartierDivisor (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)) :
    IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness] := by
  refine (simple_normal_crossings_iff _ _).mpr
    ⟨?_, fun x => coefficient_cover_normal_crossings_at T hWitness hCompat65 hres x⟩
  intro D hD
  have hD' : D = CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness := List.mem_singleton.mp hD
  subst hD'
  exact hSmooth31

end SchemeGeometry

end
