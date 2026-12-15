/- Reading edition
Compares generic orders on and off the exceptional divisor to show that a selected
boundary blowup decreases the number of maximizing pairs when minimum cardinality and
exponent remain unchanged.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryCenterSelection
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryIndexCodeOrdering
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def boundaryStepProblem (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : ResolutionProblem.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  structureMap2 := q
  ideal := I'
  mult := T.mult
  boundary := transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary

theorem boundary_step_problem_base (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').base = T.base := rfl

@[simp] theorem boundary_step_problem_scheme (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').scheme = X' := rfl

theorem boundary_step_problem_structure_map (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').structureMap2 = q := rfl

@[simp] theorem boundary_step_problem_ideal (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').ideal = I' := rfl

@[simp] theorem boundary_step_problem_mult (T : ResolutionProblem.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').mult = T.mult := rfl

@[simp] theorem boundary_step_problem_boundary (T : ResolutionProblem.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (boundaryStepProblem T π q I').boundary =
      transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary := rfl

theorem order_at_eq_off_exceptional (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).support) :
    orderAt I' x' = orderAt T.ideal (π x') := by
  have hE : exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      = (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π := by
    rw [exceptional_ideal_eq_comap]
  have hx2 : x' ∉ ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : stalkIdeal ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra hNonzero
    exact hx2 ((mem_support_iff_stalk_ne_top _ _).2 hNonzero)
  have hst : stalkIdeal (T.ideal.comap π) x' = stalkIdeal I' x' := by
    rw [← hI', stalk_ideal_mul, stalk_ideal_pow, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (order_at_eq_of_stalk_eq hst).symm.trans
    (hBasic.blowupChartAt T hT.valid X' π
      (selectedBoundaryCenter T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem generic_order_eq_off_exceptional (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (_h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ boundaryIntersectionComponents
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      (J.image (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (boundary_component_is_irreducible hC').genericPoint ∉
      (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).support) :
    genericOrder I' C' = genericOrder T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (boundary_component_is_irreducible hC').genericPoint C' :=
    boundary_component_generic_point hC'
  have hImageIrred : IsIrreducible (⇑π '' C') :=
    (boundary_component_is_irreducible hC').image _ π.continuous.continuousOn
  have hClosureImageEq : closure (⇑π '' C')
      = closure ({π (boundary_component_is_irreducible hC').genericPoint} : Set ↥T.scheme) :=
    closure_image_eq_closure_generic (f := ⇑π) π.continuous hgen
  have h2 : genericOrder T.ideal (⇑π '' C')
      = orderAt T.ideal (π (boundary_component_is_irreducible hC').genericPoint) := by
    rw [generic_order_of_irreducible T.ideal hImageIrred]
    have h3 : closure ({hImageIrred.genericPoint} : Set ↥T.scheme)
        = closure ({π (boundary_component_is_irreducible hC').genericPoint} : Set ↥T.scheme) := by
      rw [← hClosureImageEq]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [generic_order_boundary_component I' hC', h2]
  exact order_at_eq_off_exceptional hBasic hT π hπ I' hI' _ hoff

private theorem get_strict_transform_index3 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = strictTransformIdeal π Z (L.get j) := by
  have hlt : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
      < (L.map (strictTransformIdeal π Z)).length := by
    rw [strict_transform_index_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem get_exceptional_boundary_index2 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (exceptionalBoundaryIndex π Z L) = exceptionalIdeal π Z := by
  have hLenLeIndex : (L.map (strictTransformIdeal π Z)).length
      ≤ ((exceptionalBoundaryIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by
    rw [exceptional_boundary_index_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right hLenLeIndex]
  simp [exceptional_boundary_index_val]

private theorem strict_transform_index_injective2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (strictTransformIndex π Z L) := by
  intro i j hij
  have hWitness : ((strictTransformIndex π Z L i : Fin (transformedBoundary π Z L).length) : ℕ)
      = ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hij]
  rw [strict_transform_index_val, strict_transform_index_val] at hWitness
  exact Fin.val_injective hWitness

private theorem index_exceptional_or_strict {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (transformedBoundary π Z L).length) :
    i = exceptionalBoundaryIndex π Z L ∨ ∃ j : Fin L.length, strictTransformIndex π Z L j = i := by
  have hlen := transformed_boundary_length2 π Z L
  have hi : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [strict_transform_index_val])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [exceptional_boundary_index_val]
    omega

private theorem image_original_indices_of_exceptional_not_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length))
    (hnew : exceptionalBoundaryIndex π Z L ∉ J') :
    (originalBoundaryIndices π Z L J').image (strictTransformIndex π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, mem_original_boundary_indices]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases index_exceptional_or_strict π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem card_original_of_not_mem_exceptional {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalBoundaryIndex π Z L ∉ J') :
    (originalBoundaryIndices π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (originalBoundaryIndices π Z L J') (strict_transform_index_injective2 π Z L)
  rw [image_original_indices_of_exceptional_not_mem π Z L J' hnew] at h1
  exact h1.symm

private theorem card_original_add_one_of_exceptional {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalBoundaryIndex π Z L ∈ J') :
    (originalBoundaryIndices π Z L J').card + 1 = J'.card := by
  classical
  have hImageEq25 : (originalBoundaryIndices π Z L J').image (strictTransformIndex π Z L) = J'.erase (exceptionalBoundaryIndex π Z L) := by
    ext i
    simp only [Finset.mem_image, mem_original_boundary_indices, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have hStrictIndexVal : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
          = ((exceptionalBoundaryIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hc]
      rw [strict_transform_index_val, exceptional_boundary_index_val] at hStrictIndexVal
      exact absurd hStrictIndexVal (Nat.ne_of_lt j.isLt)
    · rintro ⟨hNonzero, hi⟩
      rcases index_exceptional_or_strict π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl hNonzero
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (originalBoundaryIndices π Z L J') (strict_transform_index_injective2 π Z L)
  rw [hImageEq25, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem boundary_pullback_order_formula (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      orderAt ((T.boundary.get i).comap π) x'
        = orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            orderAt (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have hGetMem : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, hxUPrime, hEpsBound9, hEpsSpec, hEpsMin⟩ :=
    hBasic.geometrySpec T hT.valid (selectedBoundaryCenter T.ideal T.mult T.boundary)
      (selected_boundary_center_smooth hBasic hT h) (selected_center_has_normal_crossings hBasic hT h) X' π hπ
      (T.boundary.get i) hGetMem x'
  refine ⟨ε, hEpsBound9, hEpsSpec, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hxUPrime⟩
      = orderAt ((T.boundary.get i).comap π) x' :=
    order_at_comap_smooth T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', hxUPrime⟩
  have e2 : orderAt ((strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', hxUPrime⟩
      = orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    order_at_comap_smooth T.base q U'.ι
      (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', hxUPrime⟩
  have stalkEquiv : orderAt ((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', hxUPrime⟩
      = orderAt (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) x' :=
    order_at_comap_smooth T.base q U'.ι
      (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) ⟨x', hxUPrime⟩
  have hmul := order_at_mul T.base (U'.ι ≫ q)
      ((strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', hxUPrime⟩
  have hLocalData := order_at_pow T.base (U'.ι ≫ q)
      ((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', hxUPrime⟩
  have h4 : orderAt (((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', hxUPrime⟩
      = (ε : ℕ∞) *
        orderAt (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) x' :=
    hLocalData.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) stalkEquiv)
  calc orderAt ((T.boundary.get i).comap π) x'
      = orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hxUPrime⟩ := e1.symm
    _ = orderAt ((strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', hxUPrime⟩ := by rw [hEpsMin]
    _ = orderAt ((strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', hxUPrime⟩
        + orderAt (((exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', hxUPrime⟩ := hmul
    _ = orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          orderAt (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem comap_foldr_mul_top {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]

theorem generic_order_add_mult_on_exceptional (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (boundaryStepProblem T π q I'))
    {J' : Finset (Fin (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ boundaryIntersectionComponents
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (boundary_component_is_irreducible hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (hFinalStandard : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ selectedBoundaryComponents T.ideal T.mult T.boundary)
    (hSpanMem10 : π (boundary_component_is_irreducible hC').genericPoint ∈ C₀) :
    genericOrder I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + genericOrder T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ boundaryIntersectionComponents (boundaryStepProblem T π q I').boundary J' := hC'
  have hEntry15 : ∀ i : Fin (transformedBoundary π
      (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length,
      ((boundary_component_is_irreducible hC').genericPoint ∈
        ((transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_mem_support_iff_mem hBasic hT' hC'' i
  have hEMem : (boundary_component_is_irreducible hC').genericPoint ∈
      (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).support := by
    have hx := (hEntry15 (exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [get_exceptional_boundary_index2] at hx
  have hExceptionalCenter : exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      ∈ (boundaryStepProblem T π q I').boundary := by
    simp only [boundary_step_problem_boundary]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hExceptionalOrder : orderAt (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary))
      (boundary_component_is_irreducible hC').genericPoint = 1 :=
    hBasic.boundary_order_eq_one (boundaryStepProblem T π q I') hT'.valid
      (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) hExceptionalCenter
      (boundary_component_is_irreducible hC').genericPoint hEMem
  have hCenterComapOrder : orderAt ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π)
      (boundary_component_is_irreducible hC').genericPoint = 1 := by
    rw [← exceptional_ideal_eq_comap]
    exact hExceptionalOrder
  have h3 : orderAt (T.ideal.comap π) (boundary_component_is_irreducible hC').genericPoint
      = (T.mult : ℕ∞) + orderAt I' (boundary_component_is_irreducible hC').genericPoint := by
    rw [← hI', order_at_mul T.base q, order_at_pow T.base q, hCenterComapOrder, mul_one]
  have hCenterSubBoundary : ∀ i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary,
      (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [selected_center_support_eq_union hBasic hT h, selected_component_union_eq_sUnion]
    rintro y ⟨C, hCMem, hYMem⟩
    exact (component_subset_support_iff_mem hBasic hT
      (selected_components_subset_components T.ideal T.mult T.boundary hCMem) i).2 hi hYMem
  have hBoundaryLocal : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (boundary_component_is_irreducible hC').genericPoint ∈ V →
      ((↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary := by
    intro i V hNotMem68 hSubset20
    have hC0Mem : C₀ ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
      selected_components_subset_components T.ideal T.mult T.boundary hC₀
    have hCZeroIrreducible : IsIrreducible C₀ := boundary_component_is_irreducible hC0Mem
    have hCZeroSupport : C₀ ⊆ (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [selected_center_support_eq_union hBasic hT h, selected_component_union_eq_sUnion]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have hClosureSub : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => hSubset20 ⟨hCZeroSupport hz.1, hz.2⟩) hclosed
    have hCZeroSub : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine hClosureSub ?_
      rw [mem_closure_iff]
      intro W hW hYMemW
      obtain ⟨z, hzC, hzW, hzV⟩ :=
        hCZeroIrreducible.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, hYMemW⟩
          ⟨π (boundary_component_is_irreducible hC').genericPoint, hSpanMem10, hNotMem68⟩
      exact ⟨z, hzW, hzC, hzV⟩
    exact (component_subset_support_iff_mem hBasic hT hC0Mem i).1 hCZeroSub
  have hGenericMem : (boundary_component_is_irreducible hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have hComapRestrict : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have hIdealComapEq : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← hComapRestrict T.ideal, hFinalStandard, comap_foldr_mul_top]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hComapRestrict]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : orderAt ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
      = orderAt (T.ideal.comap π) (boundary_component_is_irreducible hC').genericPoint :=
    order_at_comap_smooth T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
  have hBoundaryOrder : ∀ i : Fin T.boundary.length,
      orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
        = orderAt ((T.boundary.get i).comap π)
            (boundary_component_is_irreducible hC').genericPoint :=
    fun i => order_at_comap_smooth T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
  have e2 : orderAt ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
      = ∑ i : Fin T.boundary.length,
          orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩ := by
    rw [hIdealComapEq, order_at_list_product T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have stalkEquiv : ∀ i : Fin T.boundary.length,
      orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
        = (a i : ℕ∞) * orderAt ((T.boundary.get i).comap π)
            (boundary_component_is_irreducible hC').genericPoint := by
    intro i
    have hp := order_at_pow T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(boundary_component_is_irreducible hC').genericPoint, hGenericMem⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (hBoundaryOrder i))
  have h1 : orderAt (T.ideal.comap π) (boundary_component_is_irreducible hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          orderAt ((T.boundary.get i).comap π)
            (boundary_component_is_irreducible hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => stalkEquiv i
  have hBoundaryOrder2 : ∀ i : Fin T.boundary.length,
      orderAt ((T.boundary.get i).comap π)
          (boundary_component_is_irreducible hC').genericPoint
        = (((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, hEpsBound9, hEpsSpec, hEpsMin⟩ :=
      boundary_pullback_order_formula hBasic hT h π q hT'.valid.smooth hπ i
        (boundary_component_is_irreducible hC').genericPoint
    have hStrictCenter : strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (boundaryStepProblem T π q I').boundary := by
      simp only [boundary_step_problem_boundary]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)) (by simp))
    have hstrict : orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          (T.boundary.get i)) (boundary_component_is_irreducible hC').genericPoint
        = ((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (hEntry15
          (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [get_strict_transform_index3] at hmem
        have hStrictOrder : orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) (boundary_component_is_irreducible hC').genericPoint = 1 :=
          hBasic.boundary_order_eq_one (boundaryStepProblem T π q I') hT'.valid _ hStrictCenter _ hmem
        rw [hStrictOrder]
        simp [hi]
      · have hnot : (boundary_component_is_irreducible hC').genericPoint ∉
            (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((hEntry15
            (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [get_strict_transform_index3]
          exact hc
        rw [(order_at_eq_zero_iff _ _).2 hnot]
        simp [hi]
    have hEpsEq2 : ε = (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact hEpsSpec.2 ⟨⊤, trivial, fun y hy => hCenterSubBoundary i hi hy.1⟩
      · rw [if_neg hi]
        rcases hEpsBound9 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, hNotMem68, hSubset20⟩ := hEpsSpec.1 h1
          exact hi (hBoundaryLocal i V hNotMem68 hSubset20)
    rw [hEpsMin, hstrict, hExceptionalOrder, mul_one, hEpsEq2, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [originalBoundaryIndices, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have hSumEq : ∑ i : Fin T.boundary.length,
      a i * ((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have hOrderEqSum : genericOrder T.ideal C₀
      = ((∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    generic_order_eq_exponent_sum hBasic hT
      (selected_components_subset_components T.ideal T.mult T.boundary hC₀) hSpanMem10 U hU a hFinalStandard
  have hWeightedSum4 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        orderAt ((T.boundary.get i).comap π)
          (boundary_component_is_irreducible hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ selectedBoundaryIndices T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hBoundaryOrder2 i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + orderAt I' (boundary_component_is_irreducible hC').genericPoint
      = ((∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, hWeightedSum4, hSumEq, Nat.cast_add]
  rw [generic_order_boundary_component I' hC', hOrderEqSum,
    add_comm (orderAt I' (boundary_component_is_irreducible hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem maximizer_excludes_exceptional (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (boundaryStepProblem T π q I'))
    (hr : minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      = minBoundaryCardinality T.ideal T.mult T.boundary)
    (hWitness : maxGenericOrder I' T.mult
             (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      = maxGenericOrder T.ideal T.mult T.boundary)
    {J' : Finset (Fin (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (hCandMem : IsEligibleBoundaryComponent I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      (minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) J' C')
    (hpSpec2 : genericOrder I' C'
      = maxGenericOrder I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) :
    exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hMemComp : C' ∈ boundaryIntersectionComponents
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := hCandMem
    unfold IsEligibleBoundaryComponent at hc
    tauto
  have hC'' : C' ∈ boundaryIntersectionComponents (boundaryStepProblem T π q I').boundary J' := hMemComp
  have hEntry15 : ∀ i : Fin (transformedBoundary π
      (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length,
      ((boundary_component_is_irreducible hMemComp).genericPoint ∈
        ((transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_mem_support_iff_mem hBasic hT' hC'' i
  have hEMem : (boundary_component_is_irreducible hMemComp).genericPoint ∈
      (exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).support := by
    have hx := (hEntry15 (exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [get_exceptional_boundary_index2] at hx
  have hGenericMemSupport : (boundary_component_is_irreducible hMemComp).genericPoint ∈
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π).support := by
    rw [← exceptional_ideal_eq_comap]
    exact hEMem
  have hImageMemSupport : π (boundary_component_is_irreducible hMemComp).genericPoint ∈
      (selectedBoundaryCenter T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff ..).mp hGenericMemSupport
  have hGenericImageMemSupport : π (boundary_component_is_irreducible hMemComp).genericPoint ∈
      (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hImageMemSupport
  have hcos : π (boundary_component_is_irreducible hMemComp).genericPoint ∈
      orderLocus T.ideal T.mult := selected_center_subset_order_locus hBasic hT h hGenericImageMemSupport
  obtain ⟨U, hU, a, hFinalStandard⟩ := hT.localBoundaryCondition _ hcos
  have hGenericImageMemLocus : π (boundary_component_is_irreducible hMemComp).genericPoint ∈
      selectedComponentUnion T.ideal T.mult T.boundary := by
    rw [← selected_center_support_eq_union hBasic hT h]
    exact hGenericImageMemSupport
  rw [selected_component_union_eq_sUnion] at hGenericImageMemLocus
  obtain ⟨C₀, hC₀, hSpanMem10⟩ := Set.mem_sUnion.1 hGenericImageMemLocus
  have hNewSpec := generic_order_add_mult_on_exceptional hBasic hT h π q hπ I' hI' hT'
    hnew hMemComp U hU a hFinalStandard hC₀ hSpanMem10
  have hOrderEqExponent : genericOrder T.ideal C₀ = maxGenericOrder T.ideal T.mult T.boundary :=
    ((mem_selected_boundary_components T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : genericOrder I' C' = maxGenericOrder T.ideal T.mult T.boundary := by rw [hpSpec2, hWitness]
  rw [hvU, hOrderEqExponent] at hNewSpec
  have hInvLtTop : maxGenericOrder T.ideal T.mult T.boundary < ⊤ := (exponent_r_spec hBasic hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hInvLtTop)
  rw [← hN] at hNewSpec
  have hSumBalance : N + T.mult
      = (∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast hNewSpec
  have hSumBound : (∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have hMultPos : 1 ≤ T.mult := hT.valid.one_le_mult
  have hCardPos :
      1 ≤ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J') with he | hNonzero
    · exfalso
      rw [he, Finset.sum_empty] at hSumBound
      omega
    · exact Finset.card_pos.2 hNonzero
  have hBoundaryIdxSpec : ∀ j ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J',
      π (boundary_component_is_irreducible hMemComp).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (mem_original_boundary_indices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (hEntry15
      (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [get_strict_transform_index3] at hmem
    obtain ⟨ε, hEpsBound9, hEpsSpec, hEpsMin⟩ :=
      boundary_pullback_order_formula hBasic hT h π q hT'.valid.smooth hπ j
        (boundary_component_is_irreducible hMemComp).genericPoint
    have h1 : (1 : ℕ∞) ≤ orderAt (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        (T.boundary.get j)) (boundary_component_is_irreducible hMemComp).genericPoint :=
      (one_le_order_at_iff_mem_support _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ orderAt ((T.boundary.get j).comap π)
        (boundary_component_is_irreducible hMemComp).genericPoint := by
      rw [hEpsMin]
      exact le_trans h1 le_self_add
    have h3 : (boundary_component_is_irreducible hMemComp).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (one_le_order_at_iff_mem_support _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff ..).mp h3
  have hsupp : π (boundary_component_is_irreducible hMemComp).genericPoint ∈
      (boundaryIntersectionIdeal T.boundary
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')).support :=
    mem_boundary_intersection_support T.boundary
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J') _ hBoundaryIdxSpec
  obtain ⟨C₁, hCOneComponent2, hCOneMem⟩ := exists_irreducible_component_through
    (↑(boundaryIntersectionIdeal T.boundary
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ boundaryIntersectionComponents T.boundary
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J') :=
    (mem_boundary_components_iff _ _ _).2 hCOneMem
  have hGenericOrderEq : genericOrder T.ideal C₁
      = ((∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    generic_order_eq_exponent_sum hBasic hT hC₁ hCOneComponent2 U hU a hFinalStandard
  have hInvAtCard : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold IsEligibleBoundaryComponent
    refine ⟨rfl, hC₁, ?_⟩
    rw [hGenericOrderEq, hSumBound]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary r J C :=
    ⟨_, hCardPos, _, _, hInvAtCard⟩
  have hle := (min_boundary_cardinality_spec T.ideal T.mult T.boundary hex).2.2 _ hCardPos _ _ hInvAtCard
  have hCardEq : J'.card = minBoundaryCardinality I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) := by
    have hc := hCandMem
    unfold IsEligibleBoundaryComponent at hc
    exact hc.1
  have hCardSuccLe : (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_original_add_one_of_exceptional π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at hCardEq
  omega

theorem maximizing_boundary_pairs_ncard_lt (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (selectedBoundaryCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (boundaryStepProblem T π q I'))
    (_h' : minBoundaryCardinality I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      = minBoundaryCardinality T.ideal T.mult T.boundary)
    (hWitness : maxGenericOrder I' T.mult
             (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      = maxGenericOrder T.ideal T.mult T.boundary) :
    (maximizingBoundaryPairs I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)).ncard
      < (maximizingBoundaryPairs T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hMaxPairsFinite : (maximizingBoundaryPairs T.ideal T.mult T.boundary).Finite :=
    finite_maximizing_boundary_pairs hBasic hT
  have hMaxSpec := (selected_boundary_indices_spec hBasic hT h).1
  unfold AttainsMaxGenericOrder at hMaxSpec
  obtain ⟨C₀, hMaxMem, hLocalSpec⟩ := hMaxSpec
  have hCZeroMem : C₀ ∈ selectedBoundaryComponents T.ideal T.mult T.boundary :=
    (mem_selected_boundary_components T.ideal T.mult T.boundary C₀).2 ⟨hMaxMem, hLocalSpec⟩
  have hp₀ : (selectedBoundaryIndices T.ideal T.mult T.boundary, C₀)
      ∈ maximizingBoundaryPairs T.ideal T.mult T.boundary :=
    (mem_maximizing_boundary_pairs T.ideal T.mult T.boundary _).2 ⟨hMaxMem, hLocalSpec⟩
  have hπ' : isBlowup π (componentUnionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)
      (selectedBoundaryComponents T.ideal T.mult T.boundary)
      (is_open_preimage_selected_sUnion hBasic hT)) := by
    rw [← selected_center_eq_union_ideal hBasic hT h]
    exact hπ
  have htc := hBasic.resolutionSpec T hT.valid
    (selectedBoundaryIndices T.ideal T.mult T.boundary)
    (selectedBoundaryComponents T.ideal T.mult T.boundary)
    (selected_components_subset_components T.ideal T.mult T.boundary)
    (is_open_preimage_selected_sUnion hBasic hT) X' π hπ'
  rw [← selected_center_eq_union_ideal hBasic hT h] at htc
  have hMaxPairsSpec : ∀ p ∈ maximizingBoundaryPairs I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary),
      ((originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ maximizingBoundaryPairs T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ selectedBoundaryComponents T.ideal T.mult T.boundary ∧
        exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(exceptionalIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨hCandMem, hpSpec2⟩ := (mem_maximizing_boundary_pairs I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := maximizer_excludes_exceptional hBasic hT h π q hπ I' hI' hT' hr hWitness
      hCandMem hpSpec2
    have hMemComp : p.2 ∈ boundaryIntersectionComponents
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := hCandMem
      unfold IsEligibleBoundaryComponent at hc
      tauto
    have hpComponent : p.2 ∈ boundaryIntersectionComponents
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
        ((originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1).image
          (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) := by
      rw [image_original_indices_of_exceptional_not_mem π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact hMemComp
    have hgen : IsGenericPoint (boundary_component_is_irreducible hpComponent).genericPoint p.2 :=
      boundary_component_generic_point hpComponent
    obtain ⟨hoff, C, hC, hImageEq, hGenericRelation, hlast⟩ :=
      htc (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1) p.2 hpComponent _ hgen
    have hCIrreducible : IsIrreducible C := boundary_component_is_irreducible hC
    have hClosedC : IsClosed C := boundary_component_is_closed hC
    have hGenericPoint3 : IsGenericPoint hCIrreducible.genericPoint C :=
      boundary_component_generic_point hC
    have hGenericImageEq : π (boundary_component_is_irreducible hpComponent).genericPoint = hCIrreducible.genericPoint :=
      hlast _ hGenericPoint3
    have hClosureImageEq : closure (⇑π '' p.2) = C := by
      rw [closure_image_eq_closure_generic (f := ⇑π) π.continuous hgen, hGenericImageEq, hGenericPoint3]
    have hImageIrred : IsIrreducible (⇑π '' p.2) :=
      (boundary_component_is_irreducible hpComponent).image _ π.continuous.continuousOn
    have hClosureEq : closure (⇑π '' p.2) = closure C := by
      rw [hClosureImageEq, hClosedC.closure_eq]
    have hOrderEq : genericOrder I' p.2 = genericOrder T.ideal C := by
      have h1 := generic_order_eq_off_exceptional hBasic hT h π hπ I' hI' hpComponent hoff
      rw [h1]
      exact generic_order_eq_of_closure_eq T.ideal hImageIrred hCIrreducible hClosureEq
    have hOrderCEqExp : genericOrder T.ideal C = maxGenericOrder T.ideal T.mult T.boundary := by
      rw [← hOrderEq, hpSpec2, hWitness]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (mem_maximizing_boundary_pairs T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold IsEligibleBoundaryComponent
        refine ⟨?_, ?_, ?_⟩
        · rw [card_original_of_not_mem_exceptional π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := hCandMem
          unfold IsEligibleBoundaryComponent at hc
          rw [hc.1]
          exact hr
        · rw [hClosureImageEq]
          exact hC
        · rw [hClosureImageEq, hOrderCEqExp]
          exact (exponent_r_spec hBasic hT h).2.2.1
      · rw [hClosureImageEq, hOrderCEqExp]
    · rw [hClosureImageEq]
      exact hImageEq
    · rw [hClosureImageEq]
      exact hGenericRelation
  have hinj : Set.InjOn
      (fun p : Finset (Fin (transformedBoundary π
          (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (maximizingBoundaryPairs I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, hNewSpec1⟩ := hMaxPairsSpec p hp
    obtain ⟨-, -, hnew2, hNewSpec2⟩ := hMaxPairsSpec p' hp'
    have hIndicesEq : originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1
        = originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← image_original_indices_of_exceptional_not_mem π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← image_original_indices_of_exceptional_not_mem π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        hIndicesEq]
    have hsnd : p.2 = p'.2 := by
      rw [hNewSpec1, hC]
      exact hNewSpec2.symm
    exact Prod.ext hfst hsnd
  have hImageEq25 : (fun p : Finset (Fin (transformedBoundary π
        (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maximizingBoundaryPairs I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
      ⊆ maximizingBoundaryPairs T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hMaxPairsSpec p hp).1
  have hNotMem : (selectedBoundaryIndices T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (transformedBoundary π
          (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (maximizingBoundaryPairs I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (hMaxPairsSpec p hp).2.1 ?_
    rw [hsnd]
    exact hCZeroMem
  have hss : (fun p : Finset (Fin (transformedBoundary π
        (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maximizingBoundaryPairs I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
      ⊂ maximizingBoundaryPairs T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨hImageEq25, ?_⟩
    intro hContra
    apply hNotMem
    rw [hContra]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss hMaxPairsFinite
  rwa [Set.InjOn.ncard_image hinj] at hlt

end SchemeGeometry

end
