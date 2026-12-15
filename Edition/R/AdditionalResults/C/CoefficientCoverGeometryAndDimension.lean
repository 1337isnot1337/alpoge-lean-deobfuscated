/- Reading edition
Constructs adapted coefficient covers under an order bound, transports Jacobian charts to
their summands, and establishes local open immersion, standardness under additional
hypotheses, and a dimension bound.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoefficientCoverGeometry

private theorem open_immersion_pullback_fst
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem locally_open_immersion_pullback_fst {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : CoordinateCoverStage.IsLocallyOpenImmersion g) :
    CoordinateCoverStage.IsLocallyOpenImmersion fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, open_immersion_pullback_fst
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev coefficientCoverSummand (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) : Scheme.{u} :=
  (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i : T.scheme.Opens) : Scheme.{u})

abbrev coefficientSummandInclusion (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    coefficientCoverSummand T hWitness i ⟶ (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme :=
  Sigma.ι (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
    (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens j : T.scheme.Opens) : Scheme.{u})) i

theorem summand_inclusion_open_immersion (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    IsOpenImmersion (coefficientSummandInclusion T hWitness i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
      (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance instOpenImmersionSummandInclusion (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    IsOpenImmersion (coefficientSummandInclusion T hWitness i) :=
  summand_inclusion_open_immersion T hWitness i

abbrev coefficientSummandOpen (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme.Opens :=
  (coefficientSummandInclusion T hWitness i).opensRange

abbrev coefficientSummandOpenScheme (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) : Scheme.{u} :=
  ((coefficientSummandOpen T hWitness i : (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme.Opens) : Scheme.{u})

theorem summand_inclusion_range_eq (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    Set.range (coefficientSummandInclusion T hWitness i).base = Set.range (coefficientSummandOpen T hWitness i).ι.base :=
  ((coefficientSummandOpen T hWitness i).range_ι).symm

def coefficientSummandIso (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    coefficientCoverSummand T hWitness i ≅ coefficientSummandOpenScheme T hWitness i :=
  IsOpenImmersion.isoOfRangeEq (coefficientSummandInclusion T hWitness i) (coefficientSummandOpen T hWitness i).ι (summand_inclusion_range_eq T hWitness i)

theorem summand_iso_hom_comp_inclusion (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (coefficientSummandIso T hWitness i).hom ≫ (coefficientSummandOpen T hWitness i).ι = coefficientSummandInclusion T hWitness i :=
  IsOpenImmersion.lift_fac (coefficientSummandOpen T hWitness i).ι (coefficientSummandInclusion T hWitness i)
    (le_of_eq (summand_inclusion_range_eq T hWitness i))

theorem exists_coefficient_summand_open (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme) :
    ∃ i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx, x ∈ coefficientSummandOpen T hWitness i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
      (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
    (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem summand_iso_inv_comp_inclusion (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (coefficientSummandIso T hWitness i).inv ≫ coefficientSummandInclusion T hWitness i = (coefficientSummandOpen T hWitness i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem summand_inclusion_comp_projection (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    coefficientSummandInclusion T hWitness i ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness =
      ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι := by
  rw [CoordinateCoverResolutionEquations.projection_eq_open_coproduct_map]
  exact sigma_iota_coproduct T.scheme (CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i

theorem summand_open_comp_projection (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    (coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness =
      (coefficientSummandIso T hWitness i).inv ≫ ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι := by
  have h := summand_iso_inv_comp_inclusion T hWitness i
  calc (coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness
      = ((coefficientSummandIso T hWitness i).inv ≫ coefficientSummandInclusion T hWitness i) ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness := by rw [h]
    _ = (coefficientSummandIso T hWitness i).inv ≫ (coefficientSummandInclusion T hWitness i ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
        Category.assoc _ _ _
    _ = (coefficientSummandIso T hWitness i).inv ≫ ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι := by
        rw [summand_inclusion_comp_projection T hWitness i]

theorem restrict_ideal_summand_open (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx)
    (J : (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme.IdealSheafData) :
    restrictIdeal2 J (coefficientSummandOpen T hWitness i) = (J.comap (coefficientSummandInclusion T hWitness i)).comap (coefficientSummandIso T hWitness i).inv := by
  simp only [restrict_ideal_eq_comap, ← summand_iso_inv_comp_inclusion T hWitness i,
    Scheme.IdealSheafData.comap_comp]

theorem cover_projection_locally_open (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    CoordinateCoverStage.IsLocallyOpenImmersion (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) := by
  intro x
  obtain ⟨i, hxi⟩ := exists_coefficient_summand_open T hWitness x
  have hψ : IsOpenImmersion ((coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) := by
    rw [summand_open_comp_projection T hWitness i]
    infer_instance
  refine ⟨coefficientSummandOpen T hWitness i, hxi, ?_⟩
  exact hψ

private theorem summand_chart_map_comp (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i) n) :
    ((coefficientSummandIso T hWitness i).inv ≫ c.map) ≫ affineSpaceProjection2 T.base n =
      (coefficientSummandOpen T hWitness i).ι ≫ (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) := by
  have h1 : c.map ≫ affineSpaceProjection2 T.base n =
      ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι ≫ T.structureMap2 := c.map_comp2
  have h2 := summand_open_comp_projection T hWitness i
  calc ((coefficientSummandIso T hWitness i).inv ≫ c.map) ≫ affineSpaceProjection2 T.base n
      = (coefficientSummandIso T hWitness i).inv ≫ (c.map ≫ affineSpaceProjection2 T.base n) := Category.assoc _ _ _
    _ = (coefficientSummandIso T hWitness i).inv ≫ (((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι ≫ T.structureMap2) := by
        rw [h1]
    _ = ((coefficientSummandIso T hWitness i).inv ≫ ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i).ι) ≫ T.structureMap2 :=
        (Category.assoc _ _ _).symm
    _ = ((coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) ≫ T.structureMap2 := by rw [h2]
    _ = (coefficientSummandOpen T hWitness i).ι ≫ (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) :=
        Category.assoc _ _ _

private theorem summand_chart_map_etale (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i) n) :
    AlgebraicGeometry.Etale ((coefficientSummandIso T hWitness i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale2
  have : IsIso (coefficientSummandIso T hWitness i).inv := inferInstance
  have : IsOpenImmersion (coefficientSummandIso T hWitness i).inv := inferInstance
  have : AlgebraicGeometry.Etale (coefficientSummandIso T hWitness i).inv := inferInstance
  infer_instance

def coefficientSummandChart (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i) n) :
    EtaleCoordinateChart (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) (coefficientSummandOpen T hWitness i) n where
  map := (coefficientSummandIso T hWitness i).inv ≫ c.map
  map_comp2 := summand_chart_map_comp T hWitness i c
  etale2 := summand_chart_map_etale T hWitness i c

theorem summand_chart_coordinate_ideal (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens i) n)
    (S : Finset (Fin n)) :
    (coefficientSummandChart T hWitness i c).coordinateIdeal S = (c.coordinateIdeal S).comap (coefficientSummandIso T hWitness i).inv := by
  have key : (coordinateSubspaceIdeal T.base n S).comap ((coefficientSummandIso T hWitness i).inv ≫ c.map)
      = ((coordinateSubspaceIdeal T.base n S).comap c.map).comap (coefficientSummandIso T hWitness i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (coefficientSummandChart T hWitness i c).coordinateIdeal S
      = (coordinateSubspaceIdeal T.base n S).comap ((coefficientSummandIso T hWitness i).inv ≫ c.map) :=
    EtaleCoordinateChart.coordinate_ideal_eq_comap (coefficientSummandChart T hWitness i c) S
  have h2 : (c.coordinateIdeal S).comap (coefficientSummandIso T hWitness i).inv
      = ((coordinateSubspaceIdeal T.base n S).comap c.map).comap (coefficientSummandIso T hWitness i).inv :=
    congrArg (fun J => J.comap (coefficientSummandIso T hWitness i).inv) (EtaleCoordinateChart.coordinate_ideal_eq_comap c S)
  exact h1.trans (key.trans h2.symm)

private theorem compact_space_of_quasi_compact_spec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem exists_adapted_coefficient_open (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (h : ∀ x : ↥T.scheme,
      orderAt (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) x ≤ ((CoordinateCoverResolutionEquations.problemCoefficientWeight T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (orderLocus (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : EtaleCoordinateChart T.structureMap2 V n) (j : Fin n),
            J = c.coordinateIdeal {j} ∧
              CoordinateCoverResolution.IsAdaptedCoordinate T.base T.structureMap2
                (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) c j) := by
  classical
  have := hWitness.charZero
  have := hWitness.smooth
  have hm : 1 ≤ CoordinateCoverResolutionEquations.problemCoefficientWeight T := one_le_coefficient_weight T.mult
  by_cases hx : x ∈ orderLocus (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)
  · have hOrderEqWeight : orderAt (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) x
        = ((CoordinateCoverResolutionEquations.problemCoefficientWeight T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((mem_order_locus_iff _ _ _).1 hx)
    obtain ⟨V, hAffineBasic2, hxV, n, c, j, hLocalForm, -⟩ :=
      exists_vanishing_adapted_coordinate T.base T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) hm x hOrderEqWeight
    exact ⟨V, c.coordinateIdeal {j}, hxV, hAffineBasic2, Or.inr ⟨n, c, j, rfl, hLocalForm⟩⟩
  · have hClosedLocus : IsClosed
        (orderLocus (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)) :=
      is_closed_order_locus T.base T.structureMap2 _ _
    obtain ⟨V, n, hxV, hVW, hAffineBasic2, -⟩ :=
      exists_affine_jacobian_chart_inside T.structureMap2 x
        ⟨(orderLocus (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))ᶜ,
          hClosedLocus.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, hAffineBasic2, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem exists_adapted_coefficient_cover (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (h : ∀ x : ↥T.scheme,
      orderAt (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) x ≤ ((CoordinateCoverResolutionEquations.problemCoefficientWeight T : ℕ) : ℕ∞)) :
    ∃ D : CoordinateCoverResolution.CoordinateCoverData T,
      CoordinateCoverResolution.IsAdaptedCoordinateCover T D hWitness.locallyOfFiniteType (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight T) := by
  classical
  have := hWitness.locallyOfFiniteType
  have : CompactSpace ↥T.scheme := compact_space_of_quasi_compact_spec T.structureMap2 hWitness.valid6
  choose V J hxV hAffineBasic2 hOrderGap using exists_adapted_coefficient_open T hWitness h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            indexInstance := inferInstance,
            opens := fun i => V i.1,
            ideals3 := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => hAffineBasic2 i.1
  · exact fun i => hOrderGap i.1

def coefficientProblem (T : ResolutionProblem.{u}) (hWitness : T.Valid3) : ResolutionProblem.{u} where
  base := T.base
  scheme := T.scheme
  structureMap2 := T.structureMap2
  ideal := CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness
  mult := CoordinateCoverResolutionEquations.problemCoefficientWeight T
  boundary := T.boundary

@[simp] theorem coefficient_problem_base (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).base = T.base := rfl

@[simp] theorem coefficient_problem_scheme (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).scheme = T.scheme := rfl

@[simp] theorem coefficient_problem_structure_map (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).structureMap2 = T.structureMap2 := rfl

@[simp] theorem coefficient_problem_ideal (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).ideal = CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness := rfl

@[simp] theorem coefficient_problem_mult (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).mult = CoordinateCoverResolutionEquations.problemCoefficientWeight T := rfl

@[simp] theorem coefficient_problem_boundary (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (coefficientProblem T hWitness).boundary = T.boundary := rfl

theorem coefficient_problem_standard (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hnz : SupportContainsNoComponent (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)) :
    (coefficientProblem T hWitness).Valid3 :=
  { charZero := hWitness.charZero
    locallyOfFiniteType := hWitness.locallyOfFiniteType
    ideal_ne_zero := hnz
    one_le_mult := one_le_coefficient_weight T.mult
    valid6 := hWitness.valid6
    smooth := hWitness.smooth
    hChart8 := hWitness.hChart8 }

theorem coefficient_cover_eq_pullback (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness =
      (coefficientProblem T hWitness).pullbackAlong (CoordinateCoverResolutionEquations.coefficientCover T hWitness).coverScheme
        (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
  rfl

theorem coefficient_cover_affine (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)) :
    AlgebraicGeometry.IsAffine (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme :=
  is_affine_open_coproduct T.scheme (CoordinateCoverResolutionEquations.coefficientCover T hWitness).opens hCompat65.hOpensAffine

theorem coefficient_cover_quasi_compact (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)) :
    AlgebraicGeometry.QuasiCompact (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) := by
  have : AlgebraicGeometry.IsAffine ((CoordinateCoverResolutionEquations.coefficientCover T hWitness).coverScheme) :=
    coefficient_cover_affine T hWitness hCompat65
  have : AlgebraicGeometry.IsAffine (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme :=
    coefficient_cover_affine T hWitness hCompat65
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U hUOpen hUProp3
  by_cases hEmpty8 : U = ∅
  · subst hEmpty8
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have hUUniv : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty8
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst hUUniv
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem coefficient_cover_problem_standard (ci : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (T : ResolutionProblem.{u})
    (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T))
    (hnz : SupportContainsNoComponent (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness)) :
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).Valid3 := by
  have hProjSmooth : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
    CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection T hWitness
  have hqc : AlgebraicGeometry.QuasiCompact (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) :=
    coefficient_cover_quasi_compact T hWitness hCompat65
  have key :=
    @AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.pullbackCompat ci (coefficientProblem T hWitness)
      (coefficient_problem_standard T hWitness hnz) (CoordinateCoverResolutionEquations.coefficientCover T hWitness).coverScheme
      (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2) (CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) hProjSmooth hqc rfl
  exact key

private theorem irreducible_closeds_empty {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem krull_dim_le_of_empty {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := irreducible_closeds_empty h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem krull_dim_ne_bot_of_point {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem krull_dim_le_of_open_immersion {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem summand_open_krull_dim_le (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx) :
    topologicalKrullDim
        ↥(↑(coefficientSummandOpen T hWitness i) : Set ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) := by
    rw [summand_open_comp_projection T hWitness i]
    infer_instance
  exact krull_dim_le_of_open_immersion
    ((coefficientSummandOpen T hWitness i).ι ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) hψ

theorem coefficient_cover_dim_le (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    schemeDimNat (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := hWitness.topologicalKrullDim_lt_top
  by_cases hEmpty9 : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme :=
      ⟨fun x => hEmpty9.elim ((CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness).base x)⟩
    exact schemeDimNat_le_of_krullDim_le _ _
      (krull_dim_le_of_empty hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp hEmpty9
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := krull_dim_ne_bot_of_point y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hmNeTop : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hmNeTop
    have hKrullDimEq : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine schemeDimNat_le_of_krullDim_le _ _ ?_ hd
    rw [hKrullDimEq]
    refine krullDim_le_nat_of_open_cover
      (fun i : (CoordinateCoverResolutionEquations.coefficientCover T hWitness).idx =>
        (↑(coefficientSummandOpen T hWitness i) : Set ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme))
      (fun i => (coefficientSummandOpen T hWitness i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := exists_coefficient_summand_open T hWitness x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have hCoverStep := summand_open_krull_dim_le T hWitness i
      rw [hKrullDimEq] at hCoverStep
      exact hCoverStep

end CoefficientCoverGeometry

end SchemeGeometry

end
