/- Reading edition
Computes monomial orders from boundary exponents and proves that the selected maximizing
components form a smooth admissible center whenever the minimum boundary cardinality is
nonzero.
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

theorem boundary_component_is_closed {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ boundaryIntersectionComponents L J) : IsClosed C := by
  have h : IsIrreducibleComponentOf C (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) :=
    (mem_boundary_components_iff L J C).1 hC
  have hclosed : IsClosed (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) :=
    (boundaryIntersectionIdeal L J).support.2
  have hClosed4 : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset hClosed4.subset

theorem boundary_component_is_irreducible {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ boundaryIntersectionComponents L J) : IsIrreducible C := by
  have h : IsIrreducibleComponentOf C (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) :=
    (mem_boundary_components_iff L J C).1 hC
  exact h.1

theorem boundary_component_generic_point {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ boundaryIntersectionComponents L J) :
    IsGenericPoint (boundary_component_is_irreducible hC).genericPoint C := by
  have hClosed4 : closure C = C := (boundary_component_is_closed hC).closure_eq
  have h : closure {(boundary_component_is_irreducible hC).genericPoint} = closure C := by
    simp
  exact h.trans hClosed4

theorem generic_order_boundary_component {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ boundaryIntersectionComponents L J) :
    genericOrder I C = orderAt I (boundary_component_is_irreducible hC).genericPoint := by
  unfold genericOrder
  exact dif_pos (boundary_component_is_irreducible hC)

theorem generic_order_of_irreducible {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : genericOrder I C = orderAt I h.genericPoint := by
  unfold genericOrder
  exact dif_pos h

theorem generic_order_eq_of_closure_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (hClosed4 : closure S = closure C) : genericOrder I S = genericOrder I C := by
  rw [generic_order_of_irreducible I hS, generic_order_of_irreducible I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, hClosed4]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem mem_support_bot {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [mem_support_iff_stalk_le_maximal, stalk_ideal_bot]
  exact bot_le

private theorem mem_support_sup {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (hIndexJ : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [mem_support_iff_stalk_le_maximal] at hI hIndexJ ⊢
  rw [stalk_ideal_sup]
  exact sup_le hI hIndexJ

private theorem mem_support_finset_sup {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact mem_support_bot x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact mem_support_sup (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem mem_boundary_intersection_support {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (boundaryIntersectionIdeal L J).support := by
  have he : boundaryIntersectionIdeal L J = J.sup fun j => L.get j :=
    (boundary_intersection_ideal_eq L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact mem_support_finset_sup L x J hx

theorem component_subset_support_iff_mem (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ boundaryIntersectionComponents T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  hBasic.component_subset_boundary_iff_mem T hT.valid J C hC i

theorem generic_point_mem_support_iff_mem (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ boundaryIntersectionComponents T.boundary J) (i : Fin T.boundary.length) :
    (boundary_component_is_irreducible hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(boundary_component_is_irreducible hC).genericPoint} = C :=
    boundary_component_generic_point hC
  have hsub := component_subset_support_iff_mem hBasic hT hC i
  have hClosed4 : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(boundary_component_is_irreducible hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have hClosureSub := hClosed4.closure_subset_iff.2 hx'
    rwa [hgen] at hClosureSub
  · intro hi
    have hmem : (boundary_component_is_irreducible hC).genericPoint ∈
        closure ({(boundary_component_is_irreducible hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem component_subset_order_locus {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ boundaryIntersectionComponents T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ genericOrder T.ideal C) :
    C ⊆ orderLocus T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  have hmem : (boundary_component_is_irreducible hC).genericPoint ∈ orderLocus T.ideal c := by
    rw [mem_order_locus_iff, ← generic_order_boundary_component T.ideal hC]
    exact hc
  have hclosed : IsClosed (orderLocus T.ideal c) :=
    is_closed_order_locus T.base T.structureMap2 T.ideal c
  have h2 : closure ({(boundary_component_is_irreducible hC).genericPoint} : Set ↥T.scheme) = C :=
    boundary_component_generic_point hC
  have hsub :
      closure ({(boundary_component_is_irreducible hC).genericPoint} : Set ↥T.scheme) ⊆
        orderLocus T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def boundaryIndicesAt {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem mem_boundary_indices_at {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ boundaryIndicesAt L x ↔ x ∈ (L.get j).support := by
  simp [boundaryIndicesAt]

theorem order_at_list_product (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    orderAt (L.foldr (· * ·) ⊤) x = (L.map (fun I => orderAt I x)).sum := by
  induction L with
  | nil => simp [order_at_top]
  | cons I L ih => simp [order_at_mul k p, ih]

theorem order_at_monomial_indicator_sum (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (hFinalStandard : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    orderAt T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.structureMap2) := inferInstance
  have h1 : orderAt (T.ideal.comap U.ι) ⟨x, hx⟩ = orderAt T.ideal x :=
    order_at_comap_smooth T.base T.structureMap2 U.ι T.ideal ⟨x, hx⟩
  have h2 : orderAt (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [hFinalStandard, order_at_list_product T.base (U.ι ≫ T.structureMap2) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have hMemBoundary : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : orderAt ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = orderAt (T.boundary.get i) x :=
      order_at_comap_smooth T.base T.structureMap2 U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [order_at_pow T.base (U.ι ≫ T.structureMap2) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have hMemSupport8 : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [hBasic.boundary_order_eq_one T hT.valid (T.boundary.get i) hMemBoundary x hmem,
        Set.indicator_of_mem hMemSupport8]
    · have hMemSupport8 : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(order_at_eq_zero_iff (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg hMemSupport8]
  calc orderAt T.ideal x = orderAt (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem indicator_one_of_not_mem {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem indicator_one_of_mem {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem generic_order_eq_exponent_sum (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ boundaryIntersectionComponents T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hFinalStandard : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    genericOrder T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(boundary_component_is_irreducible hC).genericPoint} : Set ↥T.scheme) = C :=
    boundary_component_generic_point hC
  have hGenericMem : (boundary_component_is_irreducible hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, hSplit23, hXiMemU, hXiProp⟩ :
      ∃ ξ : ↥T.scheme, genericOrder T.ideal C = orderAt T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(boundary_component_is_irreducible hC).genericPoint,
      generic_order_boundary_component T.ideal hC, hGenericMem,
      fun j => generic_point_mem_support_iff_mem hBasic hT hC j⟩
  rw [hSplit23, order_at_monomial_indicator_sum hBasic hT U a hFinalStandard ξ hXiMemU]
  have hNotInJ : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((hXiProp j).1 hm)
    rw [indicator_one_of_not_mem _ ξ h1, mul_zero]
  have hInJ : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (hXiProp j).2 hj
    rw [indicator_one_of_mem _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) hNotInJ, Finset.sum_congr rfl hInJ]
  exact (Nat.cast_sum J a).symm

theorem order_at_eq_boundary_exponent_sum (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hFinalStandard : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    orderAt T.ideal x = ((∑ j ∈ boundaryIndicesAt T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ boundaryIndicesAt T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((mem_boundary_indices_at T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ boundaryIndicesAt T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (mem_boundary_indices_at T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [order_at_monomial_indicator_sum hBasic hT U a hFinalStandard x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (boundaryIndicesAt T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem eligible_component_mem_components {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : IsEligibleBoundaryComponent I m L r J C) : C ∈ boundaryIntersectionComponents L J := by
  unfold IsEligibleBoundaryComponent at h
  simp only [mem_boundary_components_iff] at h ⊢
  tauto

theorem finite_eligible_boundary_pairs (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, IsEligibleBoundaryComponent T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        boundaryIntersectionComponents T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (hBasic.finite_boundary_components T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, hCandMem⟩
  have hmem : C ∈ boundaryIntersectionComponents T.boundary J :=
    eligible_component_mem_components T.ideal T.mult T.boundary r J C hCandMem
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem lt_top_of_le_nat_cast {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem eligible_generic_order_lt_top (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary r J C) :
    genericOrder T.ideal C < ⊤ := by
  have hC : C ∈ boundaryIntersectionComponents T.boundary J := by
    unfold IsEligibleBoundaryComponent at hCandMem
    tauto
  obtain ⟨B, hB⟩ :=
    hBasic.idealProperty T hT.valid T.ideal hT.valid.ideal_ne_zero
  rw [generic_order_boundary_component T.ideal hC]
  exact lt_top_of_le_nat_cast (hB _)

private theorem min_boundary_cardinality_eq_sInf {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minBoundaryCardinality I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L r J C} := rfl

theorem min_boundary_cardinality_spec {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsEligibleBoundaryComponent I m L r J C) :
    1 ≤ minBoundaryCardinality I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L r J C → minBoundaryCardinality I m L ≤ r) := by
  classical
  have hNonzero : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsEligibleBoundaryComponent I m L r J C}.Nonempty := hex
  have hmem : minBoundaryCardinality I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsEligibleBoundaryComponent I m L r J C} := by
    rw [min_boundary_cardinality_eq_sInf I m L]
    exact Nat.sInf_mem hNonzero
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C hCandMem
  rw [min_boundary_cardinality_eq_sInf I m L]
  exact Nat.sInf_le ⟨hr, J, C, hCandMem⟩

theorem min_boundary_cardinality_eq_zero_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minBoundaryCardinality I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L r J C := by
  rw [min_boundary_cardinality_eq_sInf I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro hNonzero
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (hNonzero ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem min_boundary_cardinality_pos {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minBoundaryCardinality I m L ≠ 0) : 1 ≤ minBoundaryCardinality I m L :=
  Nat.pos_of_ne_zero h

theorem exists_minimal_eligible_component {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minBoundaryCardinality I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsEligibleBoundaryComponent I m L r J C := by
    by_contra hc
    exact h ((min_boundary_cardinality_eq_zero_iff I m L).2 hc)
  exact (min_boundary_cardinality_spec I m L hex).2.1

private theorem exponent_r_eq_iSup {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    maxGenericOrder I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) J C, genericOrder I C :=
  rfl

theorem exponent_r_spec (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary) J C ∧
          genericOrder T.ideal C = maxGenericOrder T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary) J C →
          genericOrder T.ideal C ≤ maxGenericOrder T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ maxGenericOrder T.ideal T.mult T.boundary) ∧
      maxGenericOrder T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, hJCSpec⟩ := exists_minimal_eligible_component T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, IsEligibleBoundaryComponent T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨minBoundaryCardinality T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (finite_eligible_boundary_pairs hBasic hT).subset hsub
  have hNonzero : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), hJCSpec⟩
  obtain ⟨p₀, hp0Mem, hp0Max⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => genericOrder T.ideal q.2) hfin hNonzero
  have hSelected : IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := hp0Mem
  have hFactorEq19 : maxGenericOrder T.ideal T.mult T.boundary = genericOrder T.ideal p₀.2 := by
    rw [exponent_r_eq_iSup]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact hp0Max (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le hSelected le_rfl))
  refine ⟨⟨p₀.1, p₀.2, hSelected, hFactorEq19.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [hFactorEq19]
    exact hp0Max (J, C) hc
  · rw [hFactorEq19]
    have hcomp := hSelected
    unfold IsEligibleBoundaryComponent at hcomp
    exact hcomp.2.2
  · rw [hFactorEq19]
    exact eligible_generic_order_lt_top hBasic hT hSelected

theorem exists_boundary_subset_of_nonzero (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), AttainsMaxGenericOrder T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, hCandMem, hSplit23⟩ := (exponent_r_spec hBasic hT h).1
  refine ⟨J, ?_⟩
  unfold AttainsMaxGenericOrder
  exact ⟨C, hCandMem, hSplit23⟩

private theorem max_boundary_index_code_eq_sSup {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    maxBoundaryIndexCode I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧ boundaryIndexCode J = c} := rfl

private theorem maximizing_pair_card {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (hIndexJ : AttainsMaxGenericOrder I m L J) :
    J.card = minBoundaryCardinality I m L := by
  unfold AttainsMaxGenericOrder at hIndexJ
  obtain ⟨C, hCandMem, -⟩ := hIndexJ
  unfold IsEligibleBoundaryComponent at hCandMem
  exact hCandMem.1

theorem selected_boundary_indices_spec (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    AttainsMaxGenericOrder T.ideal T.mult T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), AttainsMaxGenericOrder T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (MonomialInvariant.sortedPositions J)
            (MonomialInvariant.sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨chart, hChartMax⟩ := exists_boundary_subset_of_nonzero hBasic hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      AttainsMaxGenericOrder T.ideal T.mult T.boundary J ∧ boundaryIndexCode J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => boundaryIndexCode J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have hNonzero : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      AttainsMaxGenericOrder T.ideal T.mult T.boundary J ∧ boundaryIndexCode J = c}.Nonempty :=
    ⟨boundaryIndexCode chart, ⟨chart, hChartMax, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      AttainsMaxGenericOrder T.ideal T.mult T.boundary J ∧
        boundaryIndexCode J = maxBoundaryIndexCode T.ideal T.mult T.boundary := by
    have hmem : maxBoundaryIndexCode T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          AttainsMaxGenericOrder T.ideal T.mult T.boundary J ∧ boundaryIndexCode J = c} := by
      rw [max_boundary_index_code_eq_sSup]
      exact Nat.sSup_mem hNonzero hbdd
    exact hmem
  have hMaxPair : AttainsMaxGenericOrder T.ideal T.mult T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) ∧
      boundaryIndexCode (selectedBoundaryIndices T.ideal T.mult T.boundary)
        = maxBoundaryIndexCode T.ideal T.mult T.boundary := by
    unfold selectedBoundaryIndices
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨hMaxPair.1, ?_⟩
  intro J hIndexJ hJSpec
  have hcard : J.card = (selectedBoundaryIndices T.ideal T.mult T.boundary).card := by
    rw [maximizing_pair_card hIndexJ, maximizing_pair_card hMaxPair.1]
  have hlt : boundaryIndexCode (selectedBoundaryIndices T.ideal T.mult T.boundary) < boundaryIndexCode J :=
    (MonomialInvariant.indexCode_lt_iff_lex J (selectedBoundaryIndices T.ideal T.mult T.boundary) hcard).2
      hJSpec
  have hle : boundaryIndexCode J ≤ boundaryIndexCode (selectedBoundaryIndices T.ideal T.mult T.boundary) := by
    rw [hMaxPair.2, max_boundary_index_code_eq_sSup]
    exact le_csSup hbdd ⟨J, hIndexJ, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem selected_boundary_indices_card (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (selectedBoundaryIndices T.ideal T.mult T.boundary).card = minBoundaryCardinality T.ideal T.mult T.boundary := by
  have hMaxPair3 := (selected_boundary_indices_spec hBasic hT h).1
  unfold AttainsMaxGenericOrder at hMaxPair3
  obtain ⟨C, hCandMem⟩ := hMaxPair3
  unfold IsEligibleBoundaryComponent at hCandMem
  tauto

theorem selected_center_eq_top_of_min_zero {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minBoundaryCardinality I m L = 0) : selectedBoundaryCenter I m L = ⊤ := by
  unfold selectedBoundaryCenter
  simp [h]

def selectedBoundaryComponents {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) (selectedBoundaryIndices I m L) C ∧
      genericOrder I C = maxGenericOrder I m L}

theorem mem_selected_boundary_components {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ selectedBoundaryComponents I m L ↔
      IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) (selectedBoundaryIndices I m L) C ∧
        genericOrder I C = maxGenericOrder I m L :=
  Iff.rfl

theorem selected_components_subset_components {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    selectedBoundaryComponents I m L ⊆ boundaryIntersectionComponents L (selectedBoundaryIndices I m L) := by
  intro C hC
  exact eligible_component_mem_components I m L (minBoundaryCardinality I m L) (selectedBoundaryIndices I m L) C
    ((mem_selected_boundary_components I m L C).1 hC).1

theorem is_open_preimage_selected_sUnion (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    IsOpen (⇑(boundaryIntersectionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ selectedBoundaryComponents T.ideal T.mult T.boundary) :=
  hBasic.componentFamilyProperty T hT.valid _ _
    (selected_components_subset_components T.ideal T.mult T.boundary)

theorem selected_component_union_eq_sUnion {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    selectedComponentUnion I m L = ⋃₀ selectedBoundaryComponents I m L := by
  ext x
  simp [selectedComponentUnion, selectedBoundaryComponents, Set.mem_sUnion]

theorem is_open_preimage_selected_union (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    IsOpen (⇑(boundaryIntersectionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      selectedComponentUnion T.ideal T.mult T.boundary) := by
  rw [selected_component_union_eq_sUnion]
  exact is_open_preimage_selected_sUnion hBasic hT

private theorem open_image_eq_component_union_ideal {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(boundaryIntersectionIdeal L J).subscheme)
    (hIndexEq22 : S = ⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    openImageIdeal (boundaryIntersectionIdeal L J).subschemeι S hS = componentUnionIdeal L J 𝒞 hOpen36 := by
  subst hIndexEq22
  rfl

theorem selected_center_eq_union_ideal (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    selectedBoundaryCenter T.ideal T.mult T.boundary =
      componentUnionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)
        (selectedBoundaryComponents T.ideal T.mult T.boundary)
        (is_open_preimage_selected_sUnion hBasic hT) := by
  have hc : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(boundaryIntersectionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        selectedComponentUnion T.ideal T.mult T.boundary) :=
    ⟨h, is_open_preimage_selected_union hBasic hT⟩
  unfold selectedBoundaryCenter
  rw [dif_pos hc]
  exact open_image_eq_component_union_ideal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)
    (selectedBoundaryComponents T.ideal T.mult T.boundary) _
    (by rw [selected_component_union_eq_sUnion]) _ _

theorem selected_center_support_eq_union (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      selectedComponentUnion T.ideal T.mult T.boundary := by
  rw [selected_component_union_eq_sUnion T.ideal T.mult T.boundary,
    selected_center_eq_union_ideal hBasic hT h]
  exact hBasic.componentFamilyCompat T hT.valid _ _
    (selected_components_subset_components T.ideal T.mult T.boundary) _

theorem selected_component_union_nonempty (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (selectedComponentUnion T.ideal T.mult T.boundary).Nonempty := by
  have hMaxPair3 := (selected_boundary_indices_spec hBasic hT h).1
  unfold AttainsMaxGenericOrder at hMaxPair3
  obtain ⟨C, hCandMem, hSplit23⟩ := hMaxPair3
  have hmem : C ∈ selectedBoundaryComponents T.ideal T.mult T.boundary :=
    (mem_selected_boundary_components T.ideal T.mult T.boundary C).2 ⟨hCandMem, hSplit23⟩
  have hC : C ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
    eligible_component_mem_components T.ideal T.mult T.boundary
      (minBoundaryCardinality T.ideal T.mult T.boundary) (selectedBoundaryIndices T.ideal T.mult T.boundary) C hCandMem
  obtain ⟨x, hx⟩ := (boundary_component_is_irreducible hC).1
  refine ⟨x, ?_⟩
  rw [selected_component_union_eq_sUnion T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem selected_boundary_center_ne_top (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    selectedBoundaryCenter T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := selected_component_union_nonempty hBasic hT h
  have hsupp := selected_center_support_eq_union hBasic hT h
  have hxSupport : x ∈ (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (selectedBoundaryCenter T.ideal T.mult T.boundary).support := hxSupport
  rw [mem_support_iff_stalk_ne_top, htop, stalk_ideal_top] at hx2
  exact hx2 rfl

theorem selected_boundary_center_smooth (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).subschemeι ≫ T.structureMap2) := by
  rw [selected_center_eq_union_ideal hBasic hT h]
  exact hBasic.smooth_component_union_center T hT.valid _ _
    (selected_components_subset_components T.ideal T.mult T.boundary) _

theorem selected_center_has_normal_crossings (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    CenterHasNormalCrossings T.structureMap2 (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary := by
  rw [selected_center_eq_union_ideal hBasic hT h]
  exact hBasic.component_union_has_normal_crossings T hT.valid _ _
    (selected_components_subset_components T.ideal T.mult T.boundary) _

theorem selected_center_subset_order_locus (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      orderLocus T.ideal T.mult := by
  rw [selected_center_support_eq_union hBasic hT h,
    selected_component_union_eq_sUnion T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary)
      (selectedBoundaryIndices T.ideal T.mult T.boundary) C :=
    ((mem_selected_boundary_components T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
    eligible_component_mem_components T.ideal T.mult T.boundary
      (minBoundaryCardinality T.ideal T.mult T.boundary) (selectedBoundaryIndices T.ideal T.mult T.boundary) C hCandMem
  have hSplit23 : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    have hcomp := hCandMem
    unfold IsEligibleBoundaryComponent at hcomp
    exact hcomp.2.2
  exact component_subset_order_locus hT.valid hmem T.mult hSplit23 hxC

theorem selected_center_subset_boundary_union (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [selected_center_support_eq_union hBasic hT h,
    selected_component_union_eq_sUnion T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have hCMem2 : C ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
    selected_components_subset_components T.ideal T.mult T.boundary hC
  have hcard : (selectedBoundaryIndices T.ideal T.mult T.boundary).card =
      minBoundaryCardinality T.ideal T.mult T.boundary := selected_boundary_indices_card hBasic hT h
  have hNonzero : (selectedBoundaryIndices T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := hNonzero
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (component_subset_support_iff_mem hBasic hT hCMem2 j).2 hj
  have hMemBoundary : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, hMemBoundary, hsub hxC⟩

theorem selected_center_pullback_factorization (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (blowup2 (selectedBoundaryCenter T.ideal T.mult T.boundary)).IdealSheafData,
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
            (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.is_noetherian
  have : AlgebraicGeometry.IsNoetherian (blowup2 (selectedBoundaryCenter T.ideal T.mult T.boundary)) :=
    noetherian_of_blowup (blowup2.proj_isBlowup (selectedBoundaryCenter T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ selectedBoundaryCenter T.ideal T.mult T.boundary ^ T.mult :=
    le_center_pow_of_order_locus T.structureMap2 (selectedBoundaryCenter T.ideal T.mult T.boundary) T.ideal T.boundary
      (selected_center_has_normal_crossings hBasic hT h) T.mult (selected_center_subset_order_locus hBasic hT h)
  obtain ⟨J, hIndexJ, -⟩ :=
    blowup_exists_unique_pow_quotient
      (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
      (selectedBoundaryCenter T.ideal T.mult T.boundary) T.ideal T.mult
      (blowup2.proj_isBlowup (selectedBoundaryCenter T.ideal T.mult T.boundary)) hle
  exact ⟨J, hIndexJ⟩

theorem selected_boundary_center_admissible (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    selectedBoundaryCenter T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).subschemeι ≫ T.structureMap2) ∧
      CenterHasNormalCrossings T.structureMap2 (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∧
      (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        orderLocus T.ideal T.mult ∧
      (∃ J : (blowup2 (selectedBoundaryCenter T.ideal T.mult T.boundary)).IdealSheafData,
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
              (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) :=
  ⟨selected_boundary_center_ne_top hBasic hT h, selected_boundary_center_smooth hBasic hT h, selected_center_has_normal_crossings hBasic hT h,
    selected_center_subset_order_locus hBasic hT h,
    selected_center_pullback_factorization hBasic hT h⟩

theorem exists_irreducible_component_through {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ IsIrreducibleComponentOf C S := by
  have hSingletonPreirr : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu hWitness
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := hWitness
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, hSubT, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) hSingletonPreirr
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := hSubT (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have hImageSub2 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu hWitness hu' hv'
    obtain ⟨p, hpMem, hpu⟩ := hu'
    obtain ⟨q, hqMem4, hqv⟩ := hv'
    obtain ⟨p', hpU2, hpEq⟩ := hpMem
    obtain ⟨q', hqV2, hqValEq⟩ := hqMem4
    have hpPre : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, hpEq]
      exact hpu
    have hqPreV : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, hqValEq]
      exact hqv
    obtain ⟨r, hrMem, hrU, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (hWitness.preimage continuous_subtype_val) ⟨p', hpU2, hpPre⟩ ⟨q', hqV2, hqPreV⟩
    exact ⟨(r : ↥Y), ⟨r, hrMem, rfl⟩, hrU, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have hMaximal10 : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle hCPreirr
    have hPreimPreirr : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu hWitness hu' hv'
      obtain ⟨u₀, hu0Open, hu0Pre⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, hv0Pre⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 hWitness
      subst hu0Pre
      subst hv0Pre
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, hyMem, hyU, hyv⟩ :=
        hC'.2 u₀ v₀ hu0Open hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, hCPreirr hyMem⟩ : ↥S), hyMem, hyU, hyv⟩
    have htPre : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have hFactorEq19 : Subtype.val ⁻¹' C' = t := hmax _ hPreimPreirr htPre
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, hCPreirr hy⟩ : ↥S), ?_, rfl⟩
    rw [← hFactorEq19]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, hImageSub2, hMaximal10⟩

theorem exists_boundary_component_through {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(boundaryIntersectionIdeal L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ boundaryIntersectionComponents L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_irreducible_component_through (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (mem_boundary_components_iff L J C).2 hcomp⟩

theorem order_locus_empty_of_min_zero (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary = 0) :
    orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra hNonzero
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hNonzero
  obtain ⟨U, hxU, a, hFinalStandard⟩ := hT.localBoundaryCondition x hx
  have hOneLeMult : 1 ≤ T.mult := hT.valid.one_le_mult
  have hMultLeOrder : (T.mult : ℕ∞) ≤ orderAt T.ideal x := (mem_order_locus_iff _ _ _).1 hx
  have hSplit23 : orderAt T.ideal x
      = ((∑ j ∈ boundaryIndicesAt T.boundary x, a j : ℕ) : ℕ∞) :=
    order_at_eq_boundary_exponent_sum hBasic hT x U hxU a hFinalStandard
  have hIndicesNonempty : (boundaryIndicesAt T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (boundaryIndicesAt T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at hSplit23
      rw [hSplit23] at hMultLeOrder
      have hm0 : T.mult ≤ 0 := by exact_mod_cast hMultLeOrder
      omega
    · exact hne'
  have hxBoundarySupp : x ∈ (↑(boundaryIntersectionIdeal T.boundary (boundaryIndicesAt T.boundary x)).support :
      Set ↥T.scheme) :=
    mem_boundary_intersection_support T.boundary (boundaryIndicesAt T.boundary x) x
      fun j hj => (mem_boundary_indices_at T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_irreducible_component_through
      (↑(boundaryIntersectionIdeal T.boundary (boundaryIndicesAt T.boundary x)).support : Set ↥T.scheme) x hxBoundarySupp
  have hCMem : C ∈ boundaryIntersectionComponents T.boundary (boundaryIndicesAt T.boundary x) :=
    (mem_boundary_components_iff T.boundary (boundaryIndicesAt T.boundary x) C).2 hcomp
  have hGenericOrderSum : genericOrder T.ideal C
      = ((∑ j ∈ boundaryIndicesAt T.boundary x, a j : ℕ) : ℕ∞) :=
    generic_order_eq_exponent_sum hBasic hT hCMem hxC U hxU a hFinalStandard
  have hMultLe : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    rw [hGenericOrderSum, ← hSplit23]
    exact hMultLeOrder
  have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
      (boundaryIndicesAt T.boundary x).card (boundaryIndicesAt T.boundary x) C := by
    unfold IsEligibleBoundaryComponent
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have hNoLarger : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary r J C := (min_boundary_cardinality_eq_zero_iff _ _ _).1 h
  have hcard : 1 ≤ (boundaryIndicesAt T.boundary x).card := by
    have hpos := Finset.card_pos.2 hIndicesNonempty
    omega
  exact hNoLarger ⟨(boundaryIndicesAt T.boundary x).card, hcard,
    boundaryIndicesAt T.boundary x, C, hCandMem⟩

theorem min_zero_of_order_locus_empty {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (h : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    minBoundaryCardinality T.ideal T.mult T.boundary = 0 := by
  rw [min_boundary_cardinality_eq_zero_iff]
  rintro ⟨r, hr, J, C, hCandMem⟩
  have hC : C ∈ boundaryIntersectionComponents T.boundary J := by
    unfold IsEligibleBoundaryComponent at hCandMem
    tauto
  have hSplit23 : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
    unfold IsEligibleBoundaryComponent at hCandMem
    exact hCandMem.2.2
  have hsub : C ⊆ orderLocus T.ideal T.mult :=
    component_subset_order_locus hT hC T.mult hSplit23
  obtain ⟨x, hx⟩ := (boundary_component_is_irreducible hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def maximizingBoundaryPairs {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) p.1 p.2 ∧ genericOrder I p.2 = maxGenericOrder I m L}

theorem mem_maximizing_boundary_pairs {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ maximizingBoundaryPairs I m L ↔
      IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) p.1 p.2 ∧ genericOrder I p.2 = maxGenericOrder I m L :=
  Iff.rfl

theorem finite_maximizing_boundary_pairs (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    (maximizingBoundaryPairs T.ideal T.mult T.boundary).Finite := by
  refine (finite_eligible_boundary_pairs hBasic hT).subset ?_
  rintro ⟨J, C⟩ ⟨hCandMem, -⟩
  exact ⟨minBoundaryCardinality T.ideal T.mult T.boundary, hCandMem⟩

theorem finite_selected_boundary_components (hBasic : BoundaryIntersectionHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    (selectedBoundaryComponents T.ideal T.mult T.boundary).Finite :=
  (hBasic.finite_boundary_components T hT.valid (selectedBoundaryIndices T.ideal T.mult T.boundary)).subset
    (selected_components_subset_components T.ideal T.mult T.boundary)

end SchemeGeometry

end
