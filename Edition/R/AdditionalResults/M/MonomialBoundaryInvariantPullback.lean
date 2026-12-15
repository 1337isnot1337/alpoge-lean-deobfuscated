/- Reading edition
Combines comparisons of minimum boundary cardinality, generic order, and selected indices
to determine when a monomial boundary center pulls back unchanged or becomes the unit
ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryCenterSelection
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryIndexCodeOrdering
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

theorem field_pullback_boundary_length (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q g).boundary.length = T.boundary.length :=
  ResolutionProblem.pullback_over_field_boundary_length T Y k' q g

def toFieldPullbackIndex (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackOverField Y k' q g).boundary.length :=
  fieldPullbackBoundaryIndex T Y k' q g

@[simp]
theorem to_field_pullback_index_val (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((toFieldPullbackIndex T Y k' q g j : Fin (T.pullbackOverField Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  field_pullback_boundary_index_val T Y k' q g j

def fromFieldPullbackIndex (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.pullbackOverField Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (ResolutionProblem.pullback_over_field_boundary_length T Y k' q g)

@[simp]
theorem from_field_pullback_index_val (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullbackOverField Y k' q g).boundary.length) :
    ((fromFieldPullbackIndex T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem from_to_field_pullback_index (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    fromFieldPullbackIndex T Y k' q g (toFieldPullbackIndex T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [from_field_pullback_index_val, to_field_pullback_index_val]

@[simp]
theorem to_from_field_pullback_index (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullbackOverField Y k' q g).boundary.length) :
    toFieldPullbackIndex T Y k' q g (fromFieldPullbackIndex T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [to_field_pullback_index_val, from_field_pullback_index_val]

def toPullbackIndex (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackAlong Y q g).boundary.length :=
  pullbackBoundaryIndex T Y q g

@[simp]
theorem to_pullback_index_val (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((toPullbackIndex T Y q g j : Fin (T.pullbackAlong Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  pullback_boundary_index_val T Y q g j

theorem exists_local_boundary_power_product (T : ResolutionProblem.{u})
    (hT : IsMonomialOnOrderLocus T) (x : ↥T.scheme) (hx : x ∈ orderLocus T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, hFinalStandard⟩ := hT.localBoundaryCondition x hx
  exact ⟨U, hxU, a, hFinalStandard⟩

theorem monomial_of_local_boundary_products (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (h : ∀ x ∈ orderLocus T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    IsMonomialOnOrderLocus T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, hFinalStandard⟩ := h x hx
  exact ⟨U, hxU, a, hFinalStandard⟩

def ComponentUnionPullback (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
    ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ hOpen37 : IsOpen (⇑(boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary
          (Finset.image (toFieldPullbackIndex T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (Finset.image (toFieldPullbackIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (componentUnionIdeal T.boundary J 𝒞 hOpen36).comap g =
          componentUnionIdeal (T.pullbackOverField Y k' q g).boundary
            (Finset.image (toFieldPullbackIndex T Y k' q g) J)
            {C' | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (Finset.image (toFieldPullbackIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hOpen37

structure BoundaryPullbackHypotheses (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  componentFamily : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
    ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ hOpen37 : IsOpen (⇑(boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary
          (Finset.image (toFieldPullbackIndex T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (Finset.image (toFieldPullbackIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (componentUnionIdeal T.boundary J 𝒞 hOpen36).comap g =
          componentUnionIdeal (T.pullbackOverField Y k' q g).boundary
            (Finset.image (toFieldPullbackIndex T Y k' q g) J)
            {C' | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (Finset.image (toFieldPullbackIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hOpen37
  componentDescent : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary (Finset.image (toFieldPullbackIndex T Y k' q g) J),
      ∃ C ∈ boundaryIntersectionComponents T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ
  componentLift2 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ boundaryIntersectionComponents T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary (Finset.image (toFieldPullbackIndex T Y k' q g) J),
        y ∈ C' ∧
          ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ
  orderComap : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), orderAt (I.comap g) y = orderAt I (g y)

theorem BoundaryPullbackHypotheses.component_union_pullback {T : ResolutionProblem.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : BoundaryPullbackHypotheses T Y k' q g) : ComponentUnionPullback T Y k' q g :=
  hP.componentFamily

theorem boundary_invariant_le_iff {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (ofIdeal I m L).Le (ofIdeal I' m' L') ↔
      ((ofIdeal I m L).LexLT (ofIdeal I' m' L') ∨
        (minBoundaryCardinality I m L = minBoundaryCardinality I' m' L' ∧ maxGenericOrder I m L = maxGenericOrder I' m' L' ∧
          sortedPositions (selectedBoundaryIndices I m L) = sortedPositions (selectedBoundaryIndices I' m' L'))) :=
  Iff.rfl

theorem min_card_ne_zero_and_le_pullback (hGeometry : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : IsMonomialOnOrderLocus T)
    (hMonomial4 : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g)
    (h0 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary ≠ 0) :
    minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0 ∧
      minBoundaryCardinality T.ideal T.mult T.boundary ≤
        minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary := by
  obtain ⟨J', C', hImageCard2, hCMax, hSpecJ⟩ :=
    exists_minimal_eligible_component (T.pullbackOverField Y k' q g).ideal
      (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary h0
  have hinj : Function.Injective (fromFieldPullbackIndex T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have hIndexJ : Finset.image (toFieldPullbackIndex T Y k' q g)
      (Finset.image (fromFieldPullbackIndex T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [to_from_field_pullback_index]
    · intro hx
      exact Finset.mem_image.2 ⟨fromFieldPullbackIndex T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, to_from_field_pullback_index T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.componentDescent (Finset.image (fromFieldPullbackIndex T Y k' q g) J') C'
      (by rw [hIndexJ]; exact hCMax)
  have h4 : g (boundary_component_is_irreducible hCMax).genericPoint
      = (boundary_component_is_irreducible hC).genericPoint :=
    hgen _ _ (boundary_component_generic_point hCMax)
      (boundary_component_generic_point hC)
  have heq : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C := by
    have e1 : genericOrder (T.pullbackOverField Y k' q g).ideal C'
        = orderAt (T.pullbackOverField Y k' q g).ideal
            (boundary_component_is_irreducible hCMax).genericPoint :=
      generic_order_boundary_component _ hCMax
    have e2 : orderAt (T.pullbackOverField Y k' q g).ideal
          (boundary_component_is_irreducible hCMax).genericPoint
        = orderAt T.ideal (g (boundary_component_is_irreducible hCMax).genericPoint) :=
      hP.orderComap T.ideal _
    have hOrderEq : genericOrder T.ideal C
        = orderAt T.ideal (boundary_component_is_irreducible hC).genericPoint :=
      generic_order_boundary_component _ hC
    rw [e1, e2, h4, hOrderEq]
  have hMultLe : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ genericOrder (T.pullbackOverField Y k' q g).ideal C' := hSpecJ
    rw [heq] at hx
    exact hx
  have hCardJ : (Finset.image (fromFieldPullbackIndex T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
      (minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary)
      (Finset.image (fromFieldPullbackIndex T Y k' q g) J') C :=
    ⟨hCardJ.trans hImageCard2, hC, hMultLe⟩
  have hCardPos10 : 1 ≤ minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary r J C :=
    ⟨minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary, hCardPos10,
      Finset.image (fromFieldPullbackIndex T Y k' q g) J', C, hCandMem⟩
  have hspec := min_boundary_cardinality_spec T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ hCardPos10 _ _ hCandMem⟩
  have h1 := hspec.1
  omega

theorem pullback_exponent_le_of_min_card_eq (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g)
    (hBoundaryCard : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = minBoundaryCardinality T.ideal T.mult T.boundary)
    (h0 : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    maxGenericOrder (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary ≤ maxGenericOrder T.ideal T.mult T.boundary := by
  have hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary ≠ 0 := by
    rw [hBoundaryCard]
    exact h0
  obtain ⟨J', C', hComponentValid, hSpecJ⟩ := (exponent_r_spec hBasic hT' hMinNe3).1
  have hCardPrime :
      J'.card = minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary ∧
        C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary J' ∧
        ((T.pullbackOverField Y k' q g).mult : ℕ∞) ≤
          genericOrder (T.pullbackOverField Y k' q g).ideal C' := hComponentValid
  obtain ⟨hImageCard2, hComponentPrimeMem, hGeneric⟩ := hCardPrime
  have hIndexInjective3 : Function.Injective (fromFieldPullbackIndex T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [from_field_pullback_index_val, from_field_pullback_index_val] at h
  have hImageImage : Finset.image (toFieldPullbackIndex T Y k' q g)
      (Finset.image (fromFieldPullbackIndex T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [to_from_field_pullback_index]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨fromFieldPullbackIndex T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, to_from_field_pullback_index T Y k' q g j⟩
  have hmem : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
      (Finset.image (toFieldPullbackIndex T Y k' q g) (Finset.image (fromFieldPullbackIndex T Y k' q g) J')) := by
    rw [hImageImage]
    exact hComponentPrimeMem
  obtain ⟨C, hC, hComponentImage3, hgen⟩ :=
    hP.componentDescent (Finset.image (fromFieldPullbackIndex T Y k' q g) J') C' hmem
  have hg : g (boundary_component_is_irreducible hComponentPrimeMem).genericPoint =
      (boundary_component_is_irreducible hC).genericPoint :=
    hgen _ _ (boundary_component_generic_point hComponentPrimeMem)
      (boundary_component_generic_point hC)
  have hSplit23 : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C := by
    rw [generic_order_boundary_component (T.pullbackOverField Y k' q g).ideal hComponentPrimeMem,
      generic_order_boundary_component T.ideal hC, ← hg]
    exact hP.orderComap T.ideal (boundary_component_is_irreducible hComponentPrimeMem).genericPoint
  have hCardJ : (Finset.image (fromFieldPullbackIndex T Y k' q g) J').card
      = minBoundaryCardinality T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hIndexInjective3, hImageCard2]
    exact hBoundaryCard
  have hMultLeOrder : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    have hb := hGeneric
    rw [hSplit23] at hb
    exact hb
  have hSelected : IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
      (Finset.image (fromFieldPullbackIndex T Y k' q g) J') C :=
    And.intro hCardJ (And.intro hC hMultLeOrder)
  have hRes := (exponent_r_spec hBasic hT h0).2.1 _ _ hSelected
  rw [← hSpecJ, hSplit23]
  exact hRes

private theorem boundary_invariant_lt_iff {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (ofIdeal I m L).LexLT (ofIdeal I' m' L') ↔
      (minBoundaryCardinality I m L < minBoundaryCardinality I' m' L' ∨
        (minBoundaryCardinality I m L = minBoundaryCardinality I' m' L' ∧
          (maxGenericOrder I' m' L' < maxGenericOrder I m L ∨
            (maxGenericOrder I m L = maxGenericOrder I' m' L' ∧
              List.Lex (· < ·) (sortedPositions (selectedBoundaryIndices I m L))
                (sortedPositions (selectedBoundaryIndices I' m' L')))))) :=
  Iff.rfl

private theorem from_field_pullback_index_injective (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (fromFieldPullbackIndex T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← from_field_pullback_index_val T Y k' q g a, ← from_field_pullback_index_val T Y k' q g b, h]

private theorem to_field_pullback_index_strict_mono (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (toFieldPullbackIndex T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, to_field_pullback_index_val, to_field_pullback_index_val]
  exact h

private theorem sorted_indices_image_pullback (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    sortedPositions (Finset.image (toFieldPullbackIndex T Y k' q g) J) = sortedPositions J := by
  rw [sortedVals_image_strictMono (toFieldPullbackIndex T Y k' q g)
    (to_field_pullback_index_strict_mono T Y k' q g) J]
  simp only [to_field_pullback_index_val]
  rfl

private theorem generic_order_eq_of_generic_points (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : BoundaryPullbackHypotheses T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
      (Finset.image (toFieldPullbackIndex T Y k' q g) J))
    (hC : C ∈ boundaryIntersectionComponents T.boundary J)
    (hgen : ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ) :
    genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C := by
  have h1 := generic_order_boundary_component (T.pullbackOverField Y k' q g).ideal hC'
  have h2 := generic_order_boundary_component T.ideal hC
  have hg := hgen (boundary_component_is_irreducible hC').genericPoint
      (boundary_component_is_irreducible hC).genericPoint
      (boundary_component_generic_point hC')
      (boundary_component_generic_point hC)
  have h3 := hP.orderComap T.ideal (boundary_component_is_irreducible hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (orderAt T.ideal) hg).trans h2.symm))

theorem pullback_min_zero_or_invariant_le (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g) :
    minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = 0 ∨
      (ofIdeal T.ideal T.mult T.boundary).Le
        (ofIdeal (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary) := by
  by_cases hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary = 0
  · exact Or.inl hMinNe3
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := min_card_ne_zero_and_le_pullback hBasic T Y k' q g hT hT' hP hMinNe3
  rw [boundary_invariant_le_iff, boundary_invariant_lt_iff]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have hMain := pullback_exponent_le_of_min_card_eq hBasic T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le hMain with hLt | hImageEq13
  · exact Or.inl (Or.inr ⟨heq, Or.inl hLt⟩)
  have hBaseZero := selected_boundary_indices_spec hBasic hT h0
  have hPullbackZero := selected_boundary_indices_spec hBasic hT' hMinNe3
  have hExistsC : ∃ C : Set ↥Y,
      IsEligibleBoundaryComponent (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary
        (minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary)
        (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary) C ∧
        genericOrder (T.pullbackOverField Y k' q g).ideal C =
          maxGenericOrder (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
            (T.pullbackOverField Y k' q g).boundary := And.left hPullbackZero
  obtain ⟨C', hComponentValid, hOrderBound5⟩ := hExistsC
  have hComponentPrimeMem : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
      (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary) := And.left (And.right hComponentValid)
  have hMultLeOrder2 : ((T.pullbackOverField Y k' q g).mult : ℕ∞) ≤
      genericOrder (T.pullbackOverField Y k' q g).ideal C' := And.right (And.right hComponentValid)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (toFieldPullbackIndex T Y k' q g) B =
          selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
            (T.pullbackOverField Y k' q g).boundary ∧
        B.card = (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal
          (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary).card := by
    refine ⟨Finset.image (fromFieldPullbackIndex T Y k' q g)
      (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (toFieldPullbackIndex T Y k' q g) ∘ (fromFieldPullbackIndex T Y k' q g) = id :=
        funext (to_from_field_pullback_index T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (from_field_pullback_index_injective T Y k' q g)
  obtain ⟨B, hBMax, hBSpec⟩ := hex
  have hCMemPack : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
      (Finset.image (toFieldPullbackIndex T Y k' q g) B) := by
    rw [hBMax]
    exact hComponentPrimeMem
  obtain ⟨C, hC, -, hGen6⟩ := hP.componentDescent B C' hCMemPack
  have hComponentOrderEq : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C :=
    generic_order_eq_of_generic_points T Y k' q g hP B C' C hCMemPack hC hGen6
  have hCardMin : B.card = minBoundaryCardinality T.ideal T.mult T.boundary := by
    rw [hBSpec, selected_boundary_indices_card hBasic hT' hMinNe3]
    exact heq.symm
  have hMultLeOrder : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    rw [← hComponentOrderEq]
    exact hMultLeOrder2
  have hOrderCEqExp : genericOrder T.ideal C = maxGenericOrder T.ideal T.mult T.boundary := by
    rw [← hComponentOrderEq, hOrderBound5]
    exact hImageEq13
  have hMaximizingPair2 : AttainsMaxGenericOrder T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro hCardMin (And.intro hC hMultLeOrder)) hOrderCEqExp)
  have hBRight := And.right hBaseZero B hMaximizingPair2
  have hMemSpan10 : sortedPositions (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal
      (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary) =
      sortedPositions B := by
    rw [← hBMax]
    exact sorted_indices_image_pullback T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary))
      (sortedPositions (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal
        (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary)) with
    hOrder8 | hMiddle | hOrder8
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨hImageEq13.symm, hOrder8⟩⟩)
  · exact Or.inr ⟨heq, hImageEq13.symm, hMiddle⟩
  · rw [hMemSpan10] at hOrder8
    exact absurd hOrder8 hBRight

theorem selected_indices_eq_image_of_sorted_eq (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary) =
      sortedPositions (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal
        (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary)) :
    selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary =
      Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ sortedPositions (selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal
        (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary) :=
      (mem_sorted_positions_iff _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, hStandard9⟩ := (mem_sorted_positions_iff _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [to_field_pullback_index_val]
    exact hStandard9
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
      (mem_sorted_positions_iff _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨preimageIndex, hj2, hStandard9⟩ := (mem_sorted_positions_iff _ _).1 hmem
    have hSumEq14 : preimageIndex = toFieldPullbackIndex T Y k' q g j := by
      apply Fin.val_injective
      rw [to_field_pullback_index_val]
      exact hStandard9
    rwa [hSumEq14] at hj2

private theorem component_union_ideal_congr {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (hIndexJ : J = J') (h𝒞 : 𝒞 = 𝒞')
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (hOpen37 : IsOpen (⇑(boundaryIntersectionIdeal L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    componentUnionIdeal L J 𝒞 hOpen36 = componentUnionIdeal L J' 𝒞' hOpen37 := by
  subst hIndexJ
  subst h𝒞
  rfl

theorem field_pullback_center_of_invariants_eq (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g)
    (hBoundaryCard : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = minBoundaryCardinality T.ideal T.mult T.boundary)
    (hmax : maxGenericOrder (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = maxGenericOrder T.ideal T.mult T.boundary)
    (hch : selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary =
      Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) :
    selectedBoundaryCenter (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary =
      (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : minBoundaryCardinality T.ideal T.mult T.boundary = 0
  · have hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = 0 := by rw [hBoundaryCard]; exact h0
    rw [selected_center_eq_top_of_min_zero _ _ _ hMinNe3]
    rw [selected_center_eq_top_of_min_zero _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary ≠ 0 := by rw [hBoundaryCard]; exact h0
    obtain ⟨hOpen37, heq⟩ := hP.componentFamily (selectedBoundaryIndices T.ideal T.mult T.boundary)
      (selectedBoundaryComponents T.ideal T.mult T.boundary)
      (selected_components_subset_components T.ideal T.mult T.boundary)
      (is_open_preimage_selected_sUnion hBasic hT)
    have hCountEq : selectedBoundaryComponents (T.pullbackOverField Y k' q g).ideal
          (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary =
        {C' | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
            (Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ selectedBoundaryComponents T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨hCandMem, hOrderBound5⟩ := (mem_selected_boundary_components _ _ _ C').1 hmem
        obtain ⟨component, hComponentPrimeMem, hMultLeOrder2⟩ := hCandMem
        rw [hch] at hComponentPrimeMem
        refine ⟨hComponentPrimeMem, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.componentDescent (selectedBoundaryIndices T.ideal T.mult T.boundary) C' hComponentPrimeMem
        have hSplit23 : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C :=
          generic_order_eq_of_generic_points T Y k' q g hP
            (selectedBoundaryIndices T.ideal T.mult T.boundary) C' C hComponentPrimeMem hC hgen
        refine ⟨C, (mem_selected_boundary_components _ _ _ C).2
          ⟨⟨selected_boundary_indices_card hBasic hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← hSplit23]
          exact hMultLeOrder2
        · rw [← hSplit23, hOrderBound5]
          exact hmax
      · rintro ⟨hComponentPrimeMem, C, hCComponent, hmaps⟩
        obtain ⟨hCIrreducible2, hEvalOrder⟩ := (mem_selected_boundary_components _ _ _ C).1 hCComponent
        obtain ⟨hCardJ, hComponentMem2, hMultLeOrder⟩ := hCIrreducible2
        obtain ⟨C₀, hC₀, hCSub2, hgen⟩ :=
          hP.componentDescent (selectedBoundaryIndices T.ideal T.mult T.boundary) C' hComponentPrimeMem
        obtain ⟨x, hx⟩ := (boundary_component_is_irreducible hComponentPrimeMem).nonempty
        have hCZeroEq : C₀ = C := by
          by_contra hNonzero
          exact Set.disjoint_left.1
            (hBasic.componentStep T hT.valid _ C₀ hC₀ C hComponentMem2 hNonzero) (hCSub2 hx) (hmaps hx)
        have hSplit23 : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C₀ :=
          generic_order_eq_of_generic_points T Y k' q g hP
            (selectedBoundaryIndices T.ideal T.mult T.boundary) C' C₀ hComponentPrimeMem hC₀ hgen
        refine (mem_selected_boundary_components _ _ _ C').2
          ⟨⟨selected_boundary_indices_card hBasic hT' hMinNe3, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact hComponentPrimeMem
        · rw [hSplit23, hCZeroEq]
          exact hMultLeOrder
        · rw [hSplit23, hCZeroEq, hEvalOrder]
          exact hmax.symm
    rw [selected_center_eq_union_ideal hBasic hT' hMinNe3,
      selected_center_eq_union_ideal hBasic hT h0, heq]
    exact component_union_ideal_congr _ _ _ _ _ hch hCountEq _ _

theorem pullback_center_of_invariants_eq (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackAlong Y q g))
    (hP : BoundaryPullbackHypotheses T Y T.base q g)
    (hBoundaryCard : minBoundaryCardinality (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary = minBoundaryCardinality T.ideal T.mult T.boundary)
    (hmax : maxGenericOrder (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary = maxGenericOrder T.ideal T.mult T.boundary)
    (hch : selectedBoundaryIndices (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary =
      Finset.image (toPullbackIndex T Y q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) :
    selectedBoundaryCenter (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary =
      (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g := by
  have hMonomialPullback : IsMonomialOnOrderLocus (T.pullbackOverField Y T.base q g) := by
    rw [ResolutionProblem.pullback_over_same_field_eq T Y q g]
    exact hT'
  exact field_pullback_center_of_invariants_eq hBasic T Y T.base q g hT hMonomialPullback hP hBoundaryCard hmax hch

theorem center_comap_top_of_zero_or_lt (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g)
    (h0 : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    (hFactorEq19 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
             (T.pullbackOverField Y k' q g).boundary = 0 ∨
        (ofIdeal T.ideal T.mult T.boundary).LexLT
          (ofIdeal (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
            (T.pullbackOverField Y k' q g).boundary)) :
    (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine comap_eq_top_of_avoids_support g (selectedBoundaryCenter T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ selectedComponentUnion T.ideal T.mult T.boundary := by
    rw [← selected_center_support_eq_union hBasic hT h0]
    exact hy
  rw [selected_component_union_eq_sUnion, Set.mem_sUnion] at hmem
  obtain ⟨C, hCComponent, hyMemC⟩ := hmem
  obtain ⟨hCIrreducible2, hEvalOrder⟩ :=
    (mem_selected_boundary_components T.ideal T.mult T.boundary C).1 hCComponent
  obtain ⟨-, hComponentMem, hMultLeOrder⟩ := hCIrreducible2
  obtain ⟨C', hCMem, -, hgen⟩ :=
    hP.componentLift2 (selectedBoundaryIndices T.ideal T.mult T.boundary) C hComponentMem y hyMemC
  have hComponentOrderEq : genericOrder (T.pullbackOverField Y k' q g).ideal C' = genericOrder T.ideal C :=
    generic_order_eq_of_generic_points T Y k' q g hP
      (selectedBoundaryIndices T.ideal T.mult T.boundary) C' C hCMem hComponentMem hgen
  have hinj : Function.Injective (toFieldPullbackIndex T Y k' q g) :=
    (to_field_pullback_index_strict_mono T Y k' q g).injective
  have hImageCard2 : (Finset.image (toFieldPullbackIndex T Y k' q g)
      (selectedBoundaryIndices T.ideal T.mult T.boundary)).card
      = minBoundaryCardinality T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact selected_boundary_indices_card hBasic hT h0
  have hMultLeOrder2 : ((T.pullbackOverField Y k' q g).mult : ℕ∞)
      ≤ genericOrder (T.pullbackOverField Y k' q g).ideal C' := by
    rw [hComponentOrderEq]
    exact hMultLeOrder
  have hComponentValid : IsEligibleBoundaryComponent (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
      (Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) C' :=
    ⟨hImageCard2, hCMem, hMultLeOrder2⟩
  have hCardPos10 : 1 ≤ minBoundaryCardinality T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := min_boundary_cardinality_spec (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary
      ⟨minBoundaryCardinality T.ideal T.mult T.boundary, hCardPos10,
        Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary), C',
        hComponentValid⟩
  have hle : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary ≤ minBoundaryCardinality T.ideal T.mult T.boundary :=
    hspec.2.2 _ hCardPos10 _ _ hComponentValid
  have hSpecLeft := hspec.1
  rcases hFactorEq19 with hEq | hlt
  · omega
  rw [boundary_invariant_lt_iff] at hlt
  have hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨hImageEq13, hOthersMem⟩
  · omega
  have hComponentAux4 : IsEligibleBoundaryComponent (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary
      (minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary)
      (Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) C' := by
    rw [← hImageEq13]
    exact hComponentValid
  have hOrderBound5 : genericOrder (T.pullbackOverField Y k' q g).ideal C'
      = maxGenericOrder T.ideal T.mult T.boundary := by
    rw [hComponentOrderEq]
    exact hEvalOrder
  rcases hOthersMem with hmax | ⟨hMaxMul, hOrder8⟩
  · have hb := (exponent_r_spec hBasic hT' hMinNe3).2.1 _ _ hComponentAux4
    rw [hOrderBound5] at hb
    exact absurd hmax (not_lt.mpr hb)
  have hMaxPair : AttainsMaxGenericOrder (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary
      (Finset.image (toFieldPullbackIndex T Y k' q g) (selectedBoundaryIndices T.ideal T.mult T.boundary)) :=
    ⟨C', hComponentAux4, hOrderBound5.trans hMaxMul⟩
  have hnot := (selected_boundary_indices_spec hBasic hT' hMinNe3).2 _ hMaxPair
  rw [sorted_indices_image_pullback T Y k' q g (selectedBoundaryIndices T.ideal T.mult T.boundary)] at hnot
  exact hnot hOrder8

theorem invariant_lt_or_zero_of_center_top (hBasic : BoundaryIntersectionHypotheses.{u})
    (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : IsMonomialOnOrderLocus T)
    (hT' : IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g))
    (hP : BoundaryPullbackHypotheses T Y k' q g)
    (htop : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g = ⊤) :
    (ofIdeal T.ideal T.mult T.boundary).LexLT
        (ofIdeal (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
          (T.pullbackOverField Y k' q g).boundary) ∨
      minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = 0 := by
  by_cases hMinNe3 : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary = 0
  · exact Or.inr hMinNe3
  refine Or.inl ?_
  rcases pullback_min_zero_or_invariant_le hBasic T Y k' q g hT hT' hP with h | hle
  · exact absurd h hMinNe3
  rcases (boundary_invariant_le_iff T.ideal T.mult T.boundary (T.pullbackOverField Y k' q g).ideal
      (T.pullbackOverField Y k' q g).mult (T.pullbackOverField Y k' q g).boundary).mp hle with
    hlt | ⟨hBoundaryCard, hmax, hMemSpan10⟩
  · exact hlt
  exfalso
  have hch := selected_indices_eq_image_of_sorted_eq T Y k' q g hMemSpan10
  have hc := field_pullback_center_of_invariants_eq hBasic T Y k' q g hT hT' hP hBoundaryCard.symm hmax.symm hch
  rw [htop] at hc
  exact selected_boundary_center_ne_top hBasic hT' hMinNe3 hc

theorem monomial_comparison_of_pullback_hyps (hBasic : BoundaryIntersectionHypotheses.{u})
    (H : ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        IsMonomialOnOrderLocus (T.pullbackAlong Y q h) →
        BoundaryPullbackHypotheses T Y T.base q h) :
    OrderLocusMonomialPullbackComparison.{u} := by
  intro T hT Y q h hSmooth hq hT'
  have : AlgebraicGeometry.Smooth h := hSmooth
  have hMonomialPullback : IsMonomialOnOrderLocus (T.pullbackOverField Y T.base q h) := by
    rw [ResolutionProblem.pullback_over_same_field_eq T Y q h]
    exact hT'
  have hP : BoundaryPullbackHypotheses T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨pullback_min_zero_or_invariant_le hBasic T Y T.base q h hT hMonomialPullback hP, ?_, ?_⟩
  · rintro ⟨hrank, hMax, hRankBound5⟩
    have hBoundaryCard : minBoundaryCardinality (T.pullbackOverField Y T.base q h).ideal (T.pullbackOverField Y T.base q h).mult
        (T.pullbackOverField Y T.base q h).boundary = minBoundaryCardinality T.ideal T.mult T.boundary := hrank.symm
    have hmax : maxGenericOrder (T.pullbackOverField Y T.base q h).ideal (T.pullbackOverField Y T.base q h).mult
        (T.pullbackOverField Y T.base q h).boundary = maxGenericOrder T.ideal T.mult T.boundary := hMax.symm
    have hch : selectedBoundaryIndices (T.pullbackOverField Y T.base q h).ideal
        (T.pullbackOverField Y T.base q h).mult (T.pullbackOverField Y T.base q h).boundary =
        Finset.image (toFieldPullbackIndex T Y T.base q h) (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
      selected_indices_eq_image_of_sorted_eq T Y T.base q h hRankBound5
    exact field_pullback_center_of_invariants_eq hBasic T Y T.base q h hT hMonomialPullback hP hBoundaryCard hmax hch
  · intro htop
    exact invariant_lt_or_zero_of_center_top hBasic T Y T.base q h hT hMonomialPullback hP htop

end MonomialInvariant

end SchemeGeometry

end
