/- Reading edition
Combines coefficient cover comparisons, boundary simplification and descent hypotheses to
establish compatibility of coordinate cover resolution sequences with field extensions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveResolutionBaseChange
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.CoefficientCoverCoordinateHypersurface
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoordinateCoverResolutionDescentPart2
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.C.CoordinateIdealResolutionBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

namespace CoordinateCoverFieldBaseChange

def removeUnitBoundaryBaseMap (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (CoordinateCoverResolution.removeUnitBoundary T).base →+* L := f

def coefficientCoverBaseMap (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L]
    (f : A.base →+* L) : (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base →+* L := f

theorem coefficient_cover_structure_map (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2 = CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness ≫ T.structureMap2 :=
  CoordinateCoverResolutionEquations.coefficient_cover_problem_structure_map T hWitness

theorem base_change_fst_surjective (T : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.structureMap2 (fieldSpecMap T.base L f)).flip
    (SchemeGeometry.fieldSpecMapSurjective T.base L f)

theorem order_locus_empty_of_order_preserved (T : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (hSplit23 : ∀ y : ↥(T.baseChange2 L f).scheme,
      orderAt (T.baseChange2 L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) y))
    (hemp : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    orderLocus (T.baseChange2 L f).ideal T.mult = (∅ : Set ↥(T.baseChange2 L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (mem_order_locus_iff (T.baseChange2 L f).ideal T.mult y).1 hy
  rw [hSplit23 y] at h1
  have h2 : (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) y ∈ orderLocus T.ideal T.mult :=
    (mem_order_locus_iff T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def StandardFieldBaseChange : Prop :=
  ∀ (T : ResolutionProblem.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.Valid3 → (T.baseChange2 L f).Valid3

def OrderAtFieldBaseChange : Prop :=
  ∀ (T : ResolutionProblem.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.Valid3 → ∀ y : ↥(T.baseChange2 L f).scheme,
      orderAt (T.baseChange2 L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) y)

def AdaptedHypersurfaceFieldBaseChange : Prop :=
  ∀ (S : ResolutionProblem.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.Valid3 → (S.baseChange2 L f).Valid3 →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
        IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H) →
      IsSimpleNormalCrossings S.structureMap2 [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange2 L f).structureMap2],
          IsAdaptedHypersurface (S.baseChange2 L f).base (S.baseChange2 L f).structureMap2
            (S.baseChange2 L f).ideal (S.baseChange2 L f).mult
            (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)))) ∧
        IsSimpleNormalCrossings (S.baseChange2 L f).structureMap2
          [H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))])

private theorem comp_eq_of_factorization {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem coefficient_cover_lift_condition (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
        ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness) ≫ A.structureMap2
      = pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
        ≫ fieldSpecMap A.base L f :=
  comp_eq_of_factorization
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
    (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
    (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)
    A.structureMap2
    (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
    (fieldSpecMap A.base L f)
    (coefficient_cover_structure_map A hWitness)
    pullback.condition

def baseChangedCoverProjection (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).scheme ⟶
      (A.baseChange2 L f).scheme :=
  pullback.lift
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
        (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
      ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)
    (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
    (coefficient_cover_lift_condition A hWitness L f)

abbrev coefficientCoverComparison (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.baseChange2 L f).Valid3) : Scheme.{u} :=
  pullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)

private theorem decide_true_iff (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem not_decide_true_iff (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem remove_unit_ideals_eq_filter {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals E = List.filter q E := by
  unfold ResolutionProblem.removeUnitIdeals
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact not_decide_true_iff _ _

private theorem filter_map_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem filter_eq_map_of_boundary_equiv {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (hRemoveEq : ResolutionProblem.removeUnitIdeals (List.map (fun D => D.comap g) E)
      = ResolutionProblem.removeUnitIdeals E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_ne_top_iff_of_surjective g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← remove_unit_ideals_eq_filter hq (List.map (fun D => D.comap g) E),
      ← remove_unit_ideals_eq_filter hq E']
    exact hRemoveEq
  rw [← h1]
  exact filter_map_comap g p q hpq E

theorem remove_unit_boundary_base_change (T : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E') :
    CoordinateCoverResolution.removeUnitBoundary ((T.baseChange2 L f).withBoundary E')
      = (CoordinateCoverResolution.removeUnitBoundary T).baseChange2 L (removeUnitBoundaryBaseMap T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    base_change_fst_surjective T L f
  have hb : (CoordinateCoverResolution.removeUnitBoundary ((T.baseChange2 L f).withBoundary E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
          (CoordinateCoverResolution.removeUnitBoundary T).boundary := by
    rw [CoordinateCoverResolution.removeUnitBoundary_boundary, CoordinateCoverResolution.removeUnitBoundary_boundary,
      ResolutionProblem.with_boundary_boundary]
    refine filter_eq_map_of_boundary_equiv
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) ?_ ?_ ?_
    · intro _
      exact decide_true_iff _ _
    · intro _
      exact decide_true_iff _ _
    · have h := (ResolutionProblem.boundary_equiv_iff ((T.baseChange2 L f).boundary) E').mp hE
      rw [ResolutionProblem.base_change_boundary] at h
      exact h
  exact congrArg (fun E : List (T.baseChange2 L f).scheme.IdealSheafData =>
    (T.baseChange2 L f).withBoundary E) hb

private theorem comap_three_eq {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem map_comap_three_eq {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D prefixIdeals ih => simp only [List.map_cons, comap_three_eq, ih]

private theorem comap_eq_of_equal_composites {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_three_eq, comap_three_eq, hk]

private theorem map_comap_eq_of_equal_composites {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [map_comap_three_eq, map_comap_three_eq, hk]

private theorem structure_maps_eq_of_commuting {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem triple_comp_eq_of_squares {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem resolution_problem_mk_congr2 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    ResolutionProblem.mk k Y q I m E = ResolutionProblem.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem coefficient_cover_pullbacks_eq2 (hderiv : derivIdealCommutesWithBaseChange.{u})
    (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.baseChange2 L f).Valid3) :
    (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').pullbackAlong
        (coefficientCoverComparison A hWitness L f hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)
          ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').structureMap2)
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))
      = ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).pullbackAlong
        (coefficientCoverComparison A hWitness L f hv')
        (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)
          ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L
              (coefficientCoverBaseMap A hWitness L f)).structureMap2)
        (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f)) := by
  have hcf : baseChangedCoverProjection A hWitness L f ≫ pullback.fst A.structureMap2 (fieldSpecMap A.base L f)
      = pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
        ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness := by
    unfold baseChangedCoverProjection
    exact pullback.lift_fst _ _ _
  have hcs : baseChangedCoverProjection A hWitness L f ≫ (A.baseChange2 L f).structureMap2
      = ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).structureMap2 := by
    simp only [ResolutionProblem.base_change_structure_map]
    unfold baseChangedCoverProjection
    exact pullback.lift_snd _ _ _
  have hT : CoordinateCoverResolutionEquations.problemCoefficientIdeal (A.baseChange2 L f) hv'
      = (CoordinateCoverResolutionEquations.problemCoefficientIdeal A hWitness).comap
        (pullback.fst A.structureMap2 (fieldSpecMap A.base L f)) := by
    have : CharZero A.base := hWitness.charZero
    have : AlgebraicGeometry.Smooth A.structureMap2 := hWitness.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.structureMap2 := hWitness.locallyOfFiniteType
    have : AlgebraicGeometry.Smooth (pullback.snd A.structureMap2 (fieldSpecMap A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.structureMap2 (fieldSpecMap A.base L f)) := hv'.locallyOfFiniteType
    exact coefficient_ideal_base_change hderiv A.base L f A.structureMap2
      (pullback.snd A.structureMap2 (fieldSpecMap A.base L f))
      (pullback.fst A.structureMap2 (fieldSpecMap A.base L f))
      (IsPullback.of_hasPullback A.structureMap2 (fieldSpecMap A.base L f)) A.ideal A.mult
  have hFstEq :
      pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)
          ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv'
            ≫ pullback.fst A.structureMap2 (fieldSpecMap A.base L f)
        = pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)
          ≫ pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
              (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
            ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness :=
    triple_comp_eq_of_squares _ _ _ _ (baseChangedCoverProjection A hWitness L f) _ _ pullback.condition hcf
  have hI1 : (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').ideal
      = ((CoordinateCoverResolutionEquations.problemCoefficientIdeal A hWitness).comap
          (pullback.fst A.structureMap2 (fieldSpecMap A.base L f))).comap
        (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') := by
    rw [CoordinateCoverResolutionEquations.coefficient_cover_problem_ideal, hT]
    exact rfl
  have hI2 : ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).ideal
      = ((CoordinateCoverResolutionEquations.problemCoefficientIdeal A hWitness).comap (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)).comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))) := by
    rw [ResolutionProblem.base_change_ideal, CoordinateCoverResolutionEquations.coefficient_cover_problem_ideal]
    exact rfl
  have hBoundaryEq : (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').boundary
      = List.map (fun D => D.comap (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.structureMap2 (fieldSpecMap A.base L f)))
          A.boundary) := by
    rw [CoordinateCoverResolutionEquations.coefficient_cover_problem_boundary, ResolutionProblem.base_change_boundary]
    exact rfl
  have hBaseBoundary : ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
              (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))))
        (List.map (fun D => D.comap (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)) A.boundary) := by
    rw [ResolutionProblem.base_change_boundary, CoordinateCoverResolutionEquations.coefficient_cover_problem_boundary]
    exact rfl
  have hFstEq2 :
      pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)
          ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').structureMap2
        = pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)
          ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L
              (coefficientCoverBaseMap A hWitness L f)).structureMap2 :=
    structure_maps_eq_of_commuting _ _ _ _ _ _ _
      (CoordinateCoverResolutionEquations.coefficient_cover_problem_structure_map (A.baseChange2 L f) hv') hcs pullback.condition
  have hIdealComap :
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').ideal.comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f))
        = ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).ideal.comap
          (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)) :=
    comap_eq_of_equal_composites _ _ _ _ _ _ _ _ _ hI1 hI2 hFstEq
  have hMapEq :
      List.map
          (fun D => D.comap (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
          (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
          ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).boundary :=
    map_comap_eq_of_equal_composites _ _ _ _ _ _ _ _ _ hBoundaryEq hBaseBoundary hFstEq
  exact resolution_problem_mk_congr2 L (coefficientCoverComparison A hWitness L f hv') _ _ _ _
    (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').mult _ _ hFstEq2 hIdealComap hMapEq

private theorem flat_fst_of_is_pullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_fst_of_is_pullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem smooth_fst_of_is_pullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem is_pullback_congr_snd_left {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd sndMap : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : sndMap = snd) (ha : a = a') : CategoryTheory.IsPullback fst sndMap a' b := by
  subst hs
  subst ha
  exact h

private theorem coefficient_cover_base_change_square (A : ResolutionProblem.{u}) (hWitness : A.Valid3)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
        (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
      (baseChangedCoverProjection A hWitness L f)
      (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)
      (pullback.fst A.structureMap2 (fieldSpecMap A.base L f)) := by
  have hfst : baseChangedCoverProjection A hWitness L f ≫ pullback.fst A.structureMap2 (fieldSpecMap A.base L f)
      = pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))
        ≫ CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness := pullback.lift_fst _ _ _
  have hsnd : baseChangedCoverProjection A hWitness L f ≫ pullback.snd A.structureMap2 (fieldSpecMap A.base L f)
      = pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.structureMap2 (fieldSpecMap A.base L f))
  exact is_pullback_congr_snd_left
    (CategoryTheory.IsPullback.of_hasPullback (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
    hsnd (coefficient_cover_structure_map A hWitness)

private theorem standard_with_singleton_boundary (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (H : S.scheme.IdealSheafData) (hNormalCrossings2 : IsSimpleNormalCrossings S.structureMap2 [H]) :
    (S.withBoundary [H]).Valid3 :=
  ⟨hV.charZero, hV.locallyOfFiniteType, hV.ideal_ne_zero, hV.one_le_mult,
    hV.valid6, hV.smooth, hNormalCrossings2⟩

private theorem sequence_pullback_of_common_cover
    {baseScheme2 GlobalFlaggedBoxBound schemeZ schemeV schemeW schemeU : Scheme.{u}}
    (hh : GlobalFlaggedBoxBound ⟶ baseScheme2) (g : schemeZ ⟶ baseScheme2) (g' : schemeV ⟶ GlobalFlaggedBoxBound) (p : schemeW ⟶ GlobalFlaggedBoxBound) (projMap4 : schemeW ⟶ schemeZ)
    (q₁ : schemeU ⟶ schemeV) (q₂ : schemeU ⟶ schemeW)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (hValAux8 : AlgebraicGeometry.Surjective g')
    (hSqrtLe2 : q₁ ≫ g' = q₂ ≫ p) (hSquareEq : p ≫ hh = projMap4 ≫ g)
    (u : BlowupSequence2 schemeU) (dataV : BlowupSequence2 schemeV) (dataW : BlowupSequence2 schemeW) (dataZ : BlowupSequence2 schemeZ)
    (dA : BlowupSequence2 baseScheme2) (dataTarget : BlowupSequence2 GlobalFlaggedBoxBound)
    (hX : IsSequencePullback q₁ u dataV) (hY : IsSequencePullback q₂ u dataW)
    (hDataZ : IsSequencePullback projMap4 dataW dataZ)
    (hPullbackG : IsSequencePullback g dataZ dA) (hPullbackGp : IsSequencePullback g' dataV dataTarget) :
    IsSequencePullback hh dataTarget dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := hValAux8
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have hSurj : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have hSeqPullback : IsSequencePullback (q₁ ≫ g') u dataTarget := hX.comp hPullbackGp
  have M2 : IsSequencePullback (q₂ ≫ (projMap4 ≫ g)) u dA := hY.comp (hDataZ.comp hPullbackG)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (projMap4 ≫ g) := by
    rw [hSqrtLe2, Category.assoc, hSquareEq]
  have hCompData : IsSequencePullback ((q₁ ≫ g') ≫ hh) u dA := M2.congr_morphism hcomp.symm
  have hSeqPullbackD : IsSequencePullback (q₁ ≫ g') u (dA.flatPullback hh) := hCompData.of_comp_flat_pullback
  have heqv : dataTarget.IsSequenceIso (dA.flatPullback hh) := hSeqPullback.descend5 hSeqPullbackD (BlowupSequence2.sequenceIso_refl u)
  exact (is_sequence_pullback_flat_pullback dA hh).of_source_iso heqv.symm

private theorem coefficient_resolution_base_change
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (StructuralData : ℕ → ResolutionAlgorithm.{u}) (limitAlg : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (StructuralData j) limitAlg)
    (hStageTransfer : BoundedOrderBaseChangeStability.{u} P)
    (hBaseChangeData : StandardFieldBaseChange.{u}) (hSchemeChange : OrderAtFieldBaseChange.{u}) (hModelChange : AdaptedHypersurfaceFieldBaseChange.{u})
    (A : ResolutionProblem.{u}) (hWitness : A.Valid3) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (hFlat3 : AlgebraicGeometry.Flat (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))))
    (hStageHyp3 : CoordinateCoverStage.StageHypotheses2 P A) (hStageBaseChange : CoordinateCoverStage.StageHypotheses2 P (A.baseChange2 L f))
    (hStandardCompat : ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).dim
      ≤ (A.baseChange2 L f).dim) :
    IsSequencePullback
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
        (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness).comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
            (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L
              (coefficientCoverBaseMap A hWitness L f))))).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolutionEquations.resolveCoefficientCover A hWitness hinv (CoordinateCoverStage.indexedRecursiveResolutions StructuralData A)).toBlowupSequence := by
  have := hFlat3
  have hCoverStd : (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).Valid3 :=
    BoundarySeparation.coefficient_cover_problem_standard hCoverCenter P A hStageHyp3
  have hBaseStd : ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).Valid3 :=
    hBaseChangeData (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd
  have hadm := hModelChange (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd hBaseStd
    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness)
    (BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P A hStageHyp3)
    (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P A hStageHyp3)
  have hOrderBound2 : ∀ x : ↥((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).scheme,
      orderAt ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).ideal x
        ≤ ((((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L
            (coefficientCoverBaseMap A hWitness L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hSchemeChange (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd x]
    exact BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P A hStageHyp3 _
  exact CoordinateResolutionBaseChange.resolve_with_coordinate_ideal_pullback hderiv hCoverCenter hinv P hmono StructuralData limitAlg hspec
    A (A.baseChange2 L f) hStageHyp3.dimProp hStageBaseChange.dimProp
    (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) hCoverStd
    (BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P A hStageHyp3)
    (CoefficientCoverGeometry.coefficient_cover_dim_le A hWitness) L (coefficientCoverBaseMap A hWitness L f) hBaseStd hOrderBound2 hStandardCompat
    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness)
    (BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P A hStageHyp3)
    (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P A hStageHyp3)
    hadm.1 hadm.2 hStageTransfer

theorem descend_cover_resolution_base_change
    (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u}) (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hderiv : derivIdealCommutesWithBaseChange.{u})
    (hBaseChangeData : StandardFieldBaseChange.{u}) (hSchemeChange : OrderAtFieldBaseChange.{u}) (hModelChange : AdaptedHypersurfaceFieldBaseChange.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (StructuralData : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (StructuralData j) B)
    (hStageTransfer : BoundedOrderBaseChangeStability.{u} P)
    (hProjectionProps : CoordinateCoverStage.CoverProjectionSurjectiveFlat.{u} P)
    (A : ResolutionProblem.{u}) (hWitness : A.Valid3)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.structureMap2 (fieldSpecMap A.base L f))]
    (hv' : (A.baseChange2 L f).Valid3)
    (hStageHyp3 : CoordinateCoverStage.StageHypotheses2 P A)
    (hStageBaseChange : CoordinateCoverStage.StageHypotheses2 P (A.baseChange2 L f))
    (hStandardCompat :
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).dim
        ≤ (A.baseChange2 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)
        ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).structureMap2))
    (hQ7 : schemeDimNat (coefficientCoverComparison A hWitness L f hv') ≤ (A.baseChange2 L f).dim)
    (d : BlowupSequenceData A.scheme) (d' : BlowupSequenceData (A.baseChange2 L f).scheme)
    (hd : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover A hWitness hinv (CoordinateCoverStage.indexedRecursiveResolutions StructuralData A)).toBlowupSequence d.toBlowupSequence)
    (hd' : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (A.baseChange2 L f) hv' hinv
        (CoordinateCoverStage.indexedRecursiveResolutions StructuralData (A.baseChange2 L f))).toBlowupSequence d'.toBlowupSequence) :
    IsSequencePullback (pullback.fst A.structureMap2 (fieldSpecMap A.base L f)) d'.toBlowupSequence d.toBlowupSequence := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.structureMap2 (fieldSpecMap A.base L f)) :=
    inferInstance
  have hCoverStd2 : (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).Valid3 :=
    BoundarySeparation.coefficient_cover_problem_standard hCoverCenter P A hStageHyp3
  have hModelOfChangeStandard : (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').Valid3 :=
    BoundarySeparation.coefficient_cover_problem_standard hCoverCenter P (A.baseChange2 L f) hStageBaseChange
  have hBaseStd2 : ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).Valid3 :=
    hBaseChangeData (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd2
  have hCover := coefficient_cover_base_change_square A hWitness L f
  have hfg : AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness) :=
    CoordinateCoverResolutionEquations.flat_coefficient_cover_projection A hWitness
  have hsg : AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness) := (hProjectionProps A hStageHyp3).1
  have hProjSmooth : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness) :=
    CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection A hWitness
  have hfg' : AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') :=
    CoordinateCoverResolutionEquations.flat_coefficient_cover_projection (A.baseChange2 L f) hv'
  have hValAux8 : AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') :=
    (hProjectionProps (A.baseChange2 L f) hStageBaseChange).1
  have hChangedProjectionSmooth : AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') :=
    CoordinateCoverResolutionEquations.smooth_coefficient_cover_projection (A.baseChange2 L f) hv'
  have hFstFlat : AlgebraicGeometry.Flat (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))) :=
    flat_fst_of_is_pullback hCover hfA
  have hfp : AlgebraicGeometry.Flat (baseChangedCoverProjection A hWitness L f) :=
    flat_fst_of_is_pullback hCover.flip hfg
  have hBaseSurj : AlgebraicGeometry.Surjective (baseChangedCoverProjection A hWitness L f) :=
    surjective_fst_of_is_pullback hCover.flip hsg
  have hBaseSmooth : AlgebraicGeometry.Smooth (baseChangedCoverProjection A hWitness L f) :=
    smooth_fst_of_is_pullback hCover.flip hProjSmooth
  have hIsPullback : CategoryTheory.IsPullback
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have hFlatFst := flat_fst_of_is_pullback hIsPullback hfp
  have hForwardCompat := surjective_fst_of_is_pullback hIsPullback hBaseSurj
  have hFstProp := smooth_fst_of_is_pullback hIsPullback hBaseSmooth
  have hFlatSnd := flat_fst_of_is_pullback hIsPullback.flip hfg'
  have hReverseCompat := surjective_fst_of_is_pullback hIsPullback.flip hValAux8
  have hSndProp := smooth_fst_of_is_pullback hIsPullback.flip hChangedProjectionSmooth
  have hT : CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      = CoordinateCoverRecursion.pullbackProblem ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
        (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f)) :=
    coefficient_cover_pullbacks_eq2 hderiv A hWitness L f hv'
  have hChangedModelData : (CoordinateCoverRecursion.pullbackProblem
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
        (baseChangedCoverProjection A hWitness L f))).Valid3 :=
    @AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.pullbackCompat hSmoothEtale
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)) hBaseStd2
      (coefficientCoverComparison A hWitness L f hv')
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)
        ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).structureMap2)
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      hSndProp hqc rfl
  have hModelOfChangeData : (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
        (baseChangedCoverProjection A hWitness L f))).Valid3 := by
    rw [hT]
    exact hChangedModelData
  have hWithBoundStd : ((CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').withBoundary
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv']).Valid3 :=
    standard_with_singleton_boundary (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
      hModelOfChangeStandard (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv')
      (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P (A.baseChange2 L f) hStageBaseChange)
  have hModelBounds := @AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.pullbackCompat hSmoothEtale
    ((CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').withBoundary
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv']) hWithBoundStd
    (coefficientCoverComparison A hWitness L f hv')
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)
      ≫ (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').structureMap2)
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
    hFstProp hModelOfChangeData.valid6 rfl
  have hModelMorphism : IsSimpleNormalCrossings
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).structureMap2
      [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))] := hModelBounds.hChart8
  have hLocallyOfFiniteType2 : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).structureMap2 := hModelOfChangeData.locallyOfFiniteType
  have hModelCondition : IsAdaptedHypersurface
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).base
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).structureMap2
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).ideal
      (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))).mult
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
          (baseChangedCoverProjection A hWitness L f))) :=
    @hSmoothPullback (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').base inferInstance hModelOfChangeStandard.charZero
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').scheme
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').structureMap2 hModelOfChangeStandard.smooth
      hModelOfChangeStandard.locallyOfFiniteType (coefficientCoverComparison A hWitness L f hv')
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      hFstProp hModelOfChangeData.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').ideal
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv').mult hModelOfChangeStandard.one_le_mult
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv')
      (BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P (A.baseChange2 L f) hStageBaseChange)
  have hFiniteTypeCompat := CoordinateCoverStage.adapted_hypersurface_of_heq hT.symm
    hChangedModelData.locallyOfFiniteType hModelOfChangeData.locallyOfFiniteType
    ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
    ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
    HEq.rfl hModelCondition
  have hComapListCompat := CoordinateCoverStage.snc_of_boundary_heq hT.symm
    [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))]
    [(CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))]
    HEq.rfl hModelMorphism
  have hOrderBound : ∀ x : ↥((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).scheme,
      orderAt ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)).ideal x
        ≤ ((((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L
            (coefficientCoverBaseMap A hWitness L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hSchemeChange (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd2 x]
    exact BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P A hStageHyp3 _
  have hModelChangeSpec := hModelChange (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness) L (coefficientCoverBaseMap A hWitness L f) hCoverStd2 hBaseStd2
    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness)
    (BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P A hStageHyp3)
    (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P A hStageHyp3)
  have hX : IsSequencePullback
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (A.baseChange2 L f) hv' hinv
        (CoordinateCoverStage.indexedRecursiveResolutions StructuralData (A.baseChange2 L f))).toBlowupSequence :=
    @CoordinateResolutionPullback.coordinate_resolution_smooth_pullback hCoverCenter hSmoothEtale hContainment3 hSmoothPullback hinv P hmono StructuralData B hspec
      (A.baseChange2 L f) hStageBaseChange.dimProp
      (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv') hModelOfChangeStandard
      (BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P (A.baseChange2 L f) hStageBaseChange)
      (CoefficientCoverGeometry.coefficient_cover_dim_le (A.baseChange2 L f) hv')
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv')
      (BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P (A.baseChange2 L f) hStageBaseChange)
      (BoundarySeparation.coefficient_cover_coordinate_snc hCoverCenter P (A.baseChange2 L f) hStageBaseChange)
      (coefficientCoverComparison A hWitness L f hv')
      (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      hFstProp hFlatFst hForwardCompat hModelOfChangeData hQ7
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
      hModelCondition hModelMorphism
  have hSndSeqPullback : IsSequencePullback
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        (CoordinateCoverRecursion.pullbackProblem ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
          (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness).comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
            (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L
              (coefficientCoverBaseMap A hWitness L f))))).toPrincipalization2.toBlowupSequence2 :=
    @CoordinateResolutionPullback.coordinate_resolution_smooth_pullback hCoverCenter hSmoothEtale hContainment3 hSmoothPullback hinv P hmono StructuralData B hspec
      (A.baseChange2 L f) hStageBaseChange.dimProp
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f)) hBaseStd2 hOrderBound hStandardCompat
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal A hWitness).comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f))))
      hModelChangeSpec.1 hModelChangeSpec.2
      (coefficientCoverComparison A hWitness L f hv')
      (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
      hSndProp hFlatSnd hReverseCompat hChangedModelData hQ7
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
      hFiniteTypeCompat hComapListCompat
  have hChangedStage2 : (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        (CoordinateCoverRecursion.pullbackProblem ((CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).baseChange2 L (coefficientCoverBaseMap A hWitness L f))
          (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))).toPrincipalization2.toBlowupSequence2
      = (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv (A.baseChange2 L f) (fun S' _ i => StructuralData i S')
        (CoordinateCoverRecursion.pullbackProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem (A.baseChange2 L f) hv')
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))
        ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
          (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
            (baseChangedCoverProjection A hWitness L f)))).toPrincipalization2.toBlowupSequence2 :=
    eq_of_heq (CoordinateCoverStage.resolve_coordinate_sequence_heq hinv (A.baseChange2 L f)
      (fun S' _ i => StructuralData i S') hT.symm
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
      ((CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal (A.baseChange2 L f) hv').comap
        (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f)))
      HEq.rfl)
  have hY := hSndSeqPullback.congr_source_sequence hChangedStage2
  have hDataZ := coefficient_resolution_base_change hderiv hCoverCenter hinv P hmono StructuralData B hspec hStageTransfer
    hBaseChangeData hSchemeChange hModelChange A hWitness L f hFstFlat hStageHyp3 hStageBaseChange hStandardCompat
  exact sequence_pullback_of_common_cover (pullback.fst A.structureMap2 (fieldSpecMap A.base L f))
    (CoordinateCoverResolutionEquations.coefficientCoverProjection A hWitness) (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv')
    (baseChangedCoverProjection A hWitness L f)
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.coefficientCoverProblem A hWitness).base L (coefficientCoverBaseMap A hWitness L f)))
    (pullback.fst (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
    (pullback.snd (CoordinateCoverResolutionEquations.coefficientCoverProjection (A.baseChange2 L f) hv') (baseChangedCoverProjection A hWitness L f))
    hfA hFlatFst hfg' hForwardCompat hValAux8 pullback.condition hCover.w.symm
    _ _ _ _ _ _ hX hY hDataZ hd hd'

private theorem transfer_cover_descent_of_eq
    (hinv : IsoTransportAxioms.{u}) (StructuralData : ℕ → ResolutionAlgorithm.{u})
    {T₁ T₂ : ResolutionProblem.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.Valid3) (hv₂ : T₂.Valid3) (d : BlowupSequenceData T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : BlowupSequence2 Z)
    (hPullbackSeq : ∀ e : BlowupSequenceData T₂.scheme,
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T₂ hv₂)
          (CoordinateCoverResolutionEquations.resolveCoefficientCover T₂ hv₂ hinv
            (CoordinateCoverStage.indexedRecursiveResolutions StructuralData T₂)).toBlowupSequence e.toBlowupSequence →
        IsSequencePullback ψ' e.toBlowupSequence w)
    (hd : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T₁ hv₁)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T₁ hv₁ hinv
        (CoordinateCoverStage.indexedRecursiveResolutions StructuralData T₁)).toBlowupSequence d.toBlowupSequence) :
    IsSequencePullback ψ d.toBlowupSequence w := by
  subst hT
  have hPsiEq : ψ = ψ' := eq_of_heq hψ
  subst hPsiEq
  exact hPullbackSeq d hd

theorem cover_algorithm_base_change_of_bounds
    (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u}) (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hderiv : derivIdealCommutesWithBaseChange.{u})
    (hBaseChangeData : StandardFieldBaseChange.{u}) (hSchemeChange : OrderAtFieldBaseChange.{u}) (hModelChange : AdaptedHypersurfaceFieldBaseChange.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (StructuralData : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (StructuralData j) B)
    (hStageTransfer : BoundedOrderBaseChangeStability.{u} P)
    (hCoverCenter2 : CoordinateCoverStage.CoverCenterHypotheses hinv P StructuralData)
    (hCoverCompat2 : CoordinateCoverStage.CoverMarkedAdmissibilityDescent hinv P StructuralData)
    (hProjectionProps : CoordinateCoverStage.CoverProjectionSurjectiveFlat.{u} P)
    (htv : CoordinateCoverStage.RemoveUnitPreservesStandard.{u})
    (htm : CoordinateCoverStage.RestoreUnitMarkedAdmissibility.{u})
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))]
    (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E')
    (hV' : ((T.baseChange2 L f).withBoundary E').Valid3)
    (hP' : P ((T.baseChange2 L f).withBoundary E').dim)
    (hStandardCompat :
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV)).baseChange2 L
          (coefficientCoverBaseMap (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV) L (removeUnitBoundaryBaseMap T L f))).dim
        ≤ (T.baseChange2 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection ((CoordinateCoverResolution.removeUnitBoundary T).baseChange2 L (removeUnitBoundaryBaseMap T L f))
            (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f) (htv T hV)))
          (baseChangedCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV) L (removeUnitBoundaryBaseMap T L f))
        ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV)).baseChange2 L
            (coefficientCoverBaseMap (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV) L (removeUnitBoundaryBaseMap T L f))).structureMap2))
    (hQ7 : schemeDimNat
        (coefficientCoverComparison (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV) L (removeUnitBoundaryBaseMap T L f)
          (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f) (htv T hV)))
      ≤ (T.baseChange2 L f).dim) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData T).toBlowupSequence2 := by
  have hSplit23 : ∀ y : ↥(T.baseChange2 L f).scheme,
      orderAt (T.baseChange2 L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) y) :=
    hSchemeChange T L f hV
  have hOrderAll : ∀ x : ↥((T.baseChange2 L f).withBoundary E').scheme,
      orderAt ((T.baseChange2 L f).withBoundary E').ideal x
        ≤ ((((T.baseChange2 L f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (hSplit23 x).le.trans (hO _)
  by_cases hemp : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData T).length = 0 :=
      CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv P StructuralData T hV hP hO hemp
    have hChangedLocus2 : orderLocus ((T.baseChange2 L f).withBoundary E').ideal
        ((T.baseChange2 L f).withBoundary E').mult = ∅ :=
      order_locus_empty_of_order_preserved T L f hSplit23 hemp
    have h2 : (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData
        ((T.baseChange2 L f).withBoundary E')).length = 0 :=
      CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv P StructuralData
        ((T.baseChange2 L f).withBoundary E') hV' hP' hOrderAll hChangedLocus2
    exact IsSequencePullback.of_length_zero
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData T).toBlowupSequence2 h2 h1
  · have hStageOriginal : CoordinateCoverStage.StageHypotheses2 P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have hStageChanged : CoordinateCoverStage.StageHypotheses2 P ((T.baseChange2 L f).withBoundary E') := by
      have hLocusChange := base_change_fst_surjective T L f
      refine ⟨hP', hOrderAll, ?_, hV'⟩
      by_contra hcon
      exact hemp (order_locus_empty_of_comap_surjective
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, hdSpec⟩ :=
      CoordinateCoverStage.exists_descended_algorithm_sequence hCoverCenter2 hCoverCompat2 htv htm T hStageOriginal
    obtain ⟨d', hd', hDataTransfer⟩ :=
      CoordinateCoverStage.exists_descended_algorithm_sequence hCoverCenter2 hCoverCompat2 htv htm
        ((T.baseChange2 L f).withBoundary E') hStageChanged
    rw [hdSpec, hDataTransfer]
    have hT : CoordinateCoverResolution.removeUnitBoundary ((T.baseChange2 L f).withBoundary E')
        = (CoordinateCoverResolution.removeUnitBoundary T).baseChange2 L (removeUnitBoundaryBaseMap T L f) :=
      remove_unit_boundary_base_change T L f E' hE
    have hFlat3 : AlgebraicGeometry.Flat
        (pullback.fst (CoordinateCoverResolution.removeUnitBoundary T).structureMap2
          (fieldSpecMap (CoordinateCoverResolution.removeUnitBoundary T).base L (removeUnitBoundaryBaseMap T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
    have hStageTransformedChange : CoordinateCoverStage.StageHypotheses2 P
        ((CoordinateCoverResolution.removeUnitBoundary T).baseChange2 L (removeUnitBoundaryBaseMap T L f)) := by
      rw [← hT]
      exact hStageChanged.remove_unit_boundary htv
    refine transfer_cover_descent_of_eq hinv StructuralData hT ((hStageChanged.remove_unit_boundary htv).valid)
      (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f) (htv T hV)) d'
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) HEq.rfl d.toBlowupSequence ?_ hd'
    intro e he
    exact descend_cover_resolution_base_change hCoverCenter hSmoothEtale hContainment3 hSmoothPullback hderiv hBaseChangeData hSchemeChange hModelChange hinv P
      hmono StructuralData B hspec hStageTransfer hProjectionProps (CoordinateCoverResolution.removeUnitBoundary T) (htv T hV) L (removeUnitBoundaryBaseMap T L f)
      (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f) (htv T hV))
      (hStageOriginal.remove_unit_boundary htv) hStageTransformedChange hStandardCompat hqc hQ7 d e hd he

theorem cover_algorithm_base_change_of_descent
    (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoordinateResolutionPullback.CoefficientPenultimateContainment.{u}) (hSmoothPullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hderiv : derivIdealCommutesWithBaseChange.{u})
    (hBaseChangeData : StandardFieldBaseChange.{u}) (hSchemeChange : OrderAtFieldBaseChange.{u}) (hModelChange : AdaptedHypersurfaceFieldBaseChange.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (StructuralData : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (StructuralData j) B)
    (hStageTransfer : BoundedOrderBaseChangeStability.{u} P)
    (hCoverCenter2 : CoordinateCoverStage.CoverCenterHypotheses hinv P StructuralData)
    (hDerivMem20 : CoordinateCoverStage.CoverDescentHypotheses hinv P StructuralData B)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))]
    (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E')
    (hV' : ((T.baseChange2 L f).withBoundary E').Valid3)
    (hP' : P ((T.baseChange2 L f).withBoundary E').dim)
    (hStandardCompat :
      ((CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T)
            (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV)).baseChange2 L
          (coefficientCoverBaseMap (CoordinateCoverResolution.removeUnitBoundary T)
            (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV) L (removeUnitBoundaryBaseMap T L f))).dim
        ≤ (T.baseChange2 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (CoordinateCoverResolutionEquations.coefficientCoverProjection ((CoordinateCoverResolution.removeUnitBoundary T).baseChange2 L (removeUnitBoundaryBaseMap T L f))
            (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f)
              (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV)))
          (baseChangedCoverProjection (CoordinateCoverResolution.removeUnitBoundary T)
            (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV) L (removeUnitBoundaryBaseMap T L f))
        ≫ ((CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T)
              (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV)).baseChange2 L
            (coefficientCoverBaseMap (CoordinateCoverResolution.removeUnitBoundary T)
              (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV) L
              (removeUnitBoundaryBaseMap T L f))).structureMap2))
    (hQ7 : schemeDimNat
        (coefficientCoverComparison (CoordinateCoverResolution.removeUnitBoundary T)
          (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV) L (removeUnitBoundaryBaseMap T L f)
          (hBaseChangeData (CoordinateCoverResolution.removeUnitBoundary T) L (removeUnitBoundaryBaseMap T L f)
            (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20 T hV)))
      ≤ (T.baseChange2 L f).dim) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv StructuralData T).toBlowupSequence2 := by
  exact cover_algorithm_base_change_of_bounds hCoverCenter hSmoothEtale hContainment3 hSmoothPullback hderiv hBaseChangeData hSchemeChange hModelChange hinv P hmono
    StructuralData B hspec hStageTransfer hCoverCenter2 (CoordinateCoverStage.marked_descent_of_cover_descent hDerivMem20)
    (CoordinateCoverStage.projection_properties_of_cover_descent hDerivMem20)
    (CoordinateCoverStage.remove_unit_standard_of_cover_descent hDerivMem20)
    (CoordinateCoverStage.restore_unit_admissible_of_descent hDerivMem20)
    T hV hP hO L f E' hE hV' hP' hStandardCompat hqc hQ7

end CoordinateCoverFieldBaseChange

end SchemeGeometry

end
