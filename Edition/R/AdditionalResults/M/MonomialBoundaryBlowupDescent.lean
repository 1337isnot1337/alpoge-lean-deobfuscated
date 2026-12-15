/- Reading edition
Shows that blowing up the selected boundary center preserves monomiality on the order
locus and decreases a lexicographic measure when the new minimum boundary cardinality
remains nonzero.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryCenterSelection
import R.AdditionalResults.B.BoundaryBlowupMaximizerDecrease
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryIndexCodeOrdering
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.M.MonomialBoundaryInvariantPullback
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

noncomputable abbrev selectedBoundaryBlowup (T : ResolutionProblem.{u}) : ResolutionProblem.{u} :=
  @ResolutionProblem.mk T.base T.instField
    (blowup2 (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary) ≫ T.structureMap2)
    (divideByIdealPower (T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)))
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
        (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (transformedBoundary (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
      (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)

private theorem foldr_mul_of_fn_eq_prod2 {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem comap_fin_prod {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.comap_mul, ih, Fin.prod_univ_succ]

private theorem transformed_boundary_prod_eq {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (transformedBoundary π Z L).length,
        (((transformedBoundary π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((strictTransformIdeal π Z (L.get i)).comap W.ι) ^ a i)
          * ((exceptionalIdeal π Z).comap W.ι) ^ d := by
  classical
  have hlen : (transformedBoundary π Z L).length = L.length + 1 := transformed_boundary_length2 π Z L
  have hg1 : ∀ j : Fin L.length,
      (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = strictTransformIdeal π Z (L.get j) := by
    intro j
    simp [transformedBoundary, List.get_eq_getElem, j.isLt]
  have hg2 : (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = exceptionalIdeal π Z := by
    simp [transformedBoundary, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (transformedBoundary π Z L).length =>
        (((transformedBoundary π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((transformedBoundary π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((strictTransformIdeal π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem controlled_transform_monomial_at (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (hBlowup2 : isBlowup π Z)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (hNotMemSupport3 : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus T.ideal T.mult)
    (hSupportEq2 : (↑Z.support : Set ↥T.scheme) = ⋃₀ selectedBoundaryComponents T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (hIndexJ : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ orderLocus J T.mult) :
    MonomialInvariant.IsBoundaryMonomialAt (transformedBoundary π Z T.boundary) J x' := by
  classical
  have hMemSupportCompl : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have hLocusMem : π x' ∈ orderLocus T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact hNotMemSupport3 (by exact Scheme.IdealSheafData.mem_support_comap_iff.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ orderAt J x' := (mem_order_locus_iff _ _ _).1 hx'
      have h2 : orderAt J x' ≤ orderAt (T.ideal.comap π) x' := by
        have hmul := add_order_at_le_order_at_mul ((Z.comap π) ^ T.mult) J x'
        rw [hIndexJ] at hmul
        exact le_trans le_add_self hmul
      have h3 : orderAt (T.ideal.comap π) x' = orderAt T.ideal (π x') := by
        refine hBasic.blowupChartAt T hT.valid _ π Z hBlowup2 x' ?_ T.ideal
        rw [exceptional_ideal_eq_comap]
        exact hxe
      exact (mem_order_locus_iff _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, hUMem, a, hFinalStandard⟩ := hT.localBoundaryCondition (π x') hLocusMem
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (strictTransformIdeal π Z (T.boundary.get i)).comap V.ι *
            (exceptionalIdeal π Z).comap V.ι ^ ε := by
    intro i
    exact hBasic.geometrySpec T hT.valid Z hSmooth31 hNormalCrossings2
      _ π hBlowup2 (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose localOpen exponent27 hxV hLocalBoundary hLocalCriterion hLocalFactorization2 using hbt
  set e := ∑ i : Fin T.boundary.length, exponent27 i * a i with heDef
  have hMultLe : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have hImageMem25 : π x' ∈ Z.support := Scheme.IdealSheafData.mem_support_comap_iff.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ selectedBoundaryComponents T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ selectedBoundaryComponents T.ideal T.mult T.boundary := by
          rw [← hSupportEq2]; exact hImageMem25
        exact hmem
      have hCMem : C ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
        selected_components_subset_components _ _ _ hC
      have hSplit23 : genericOrder T.ideal C
          = ((∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        generic_order_eq_exponent_sum hBasic hT hCMem hzC U hUMem a hFinalStandard
      have hGenOrder : genericOrder T.ideal C = maxGenericOrder T.ideal T.mult T.boundary :=
        ((mem_selected_boundary_components T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ maxGenericOrder T.ideal T.mult T.boundary := by
        have hNonzero : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            order_locus_empty_of_min_zero hBasic hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact hLocusMem
          exact this.elim
        exact (exponent_r_spec hBasic hT hNonzero).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← hSplit23, hGenOrder]; exact hmax
        exact_mod_cast hcast
      have hExponent : ∀ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, exponent27 j = 1 := by
        intro j hj
        refine (hLocalCriterion j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [hSupportEq2] at hy1
        obtain ⟨C', hC', hCSpec⟩ := hy1
        exact (component_subset_support_iff_mem hBasic hT
          (selected_components_subset_components _ _ _ hC') j).2 hj hCSpec
      calc T.mult ≤ ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, exponent27 j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hExponent j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have hImageMem25 : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.mem_support_comap_iff.2 hc)
      have hExponent : ∀ i : Fin T.boundary.length, exponent27 i = 1 := by
        intro i
        refine (hLocalCriterion i).2 ⟨Z.support.compl, (hMemSupportCompl (π x')).2 hImageMem25, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (hMemSupportCompl y).1 hy.2
        exact absurd hy.1 hy2
      have hOrderEqSum : orderAt T.ideal (π x')
          = ((∑ j ∈ boundaryIndicesAt T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        order_at_eq_boundary_exponent_sum hBasic hT (π x') U hUMem a hFinalStandard
      have h1 : (T.mult : ℕ∞) ≤ orderAt T.ideal (π x') := (mem_order_locus_iff _ _ _).1 hLocusMem
      have hsum : T.mult ≤ ∑ j ∈ boundaryIndicesAt T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ boundaryIndicesAt T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← hOrderEqSum]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ boundaryIndicesAt T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hExponent j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((localOpen i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (localOpen i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with hCast2
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), hUMem⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have hBoundaryComap2 : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (strictTransformIdeal π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ exponent27 i := by
    intro i
    have hle : W ≤ localOpen i := fun y hy => Set.mem_iInter.1 hy.1 i
    have hCongr := congrArg (fun A => A.comap (X'.homOfLE hle)) (hLocalFactorization2 i)
    simpa [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
      ← restrict_ideal_of_le, exceptional_ideal_eq_comap] using hCongr
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [foldr_mul_of_fn_eq_prod2] at hFinalStandard
  have hComapEqProd : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [hFinalStandard]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := comap_fin_prod _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.comap_pow, hg]
  have hIdealProd : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((strictTransformIdeal π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [hComapEqProd]
    have hPowComap : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((strictTransformIdeal π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (exponent27 i * a i)) := by
      intro i
      rw [hBoundaryComap2 i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => hPowComap i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hEffCartier : isEffectiveCartierIdeal ((Z.comap π).comap W.ι) := by
    have h0 : isEffectiveCartierIdeal (Z.comap π) := by
      have hc := exceptionalIdeal_isLocallyPrincipal hBlowup2
      rwa [exceptional_ideal_eq_comap] at hc
    exact h0.comap_of_open_immersion W.ι
  have hExceptionalFactor : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul, hIndexJ]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((strictTransformIdeal π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((strictTransformIdeal π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hMultLe]
  have hJComap : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((strictTransformIdeal π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine pow_mul_left_cancel_of_principal hEffCartier T.mult ?_
    rw [hExceptionalFactor, hrw, hIdealProd]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [foldr_mul_of_fn_eq_prod2,
    transformed_boundary_prod_eq π Z T.boundary W a (e - T.mult), exceptional_ideal_eq_comap]
  exact hJComap

theorem selected_blowup_is_monomial (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    MonomialInvariant.IsMonomialOnOrderLocus (selectedBoundaryBlowup T) := by
  refine ⟨?_, ?_⟩
  · have key := hBasic.stageStandard T hT.valid
      (MarkedBlowupSequenceData.singleBlowupMarked T.structureMap2 T.ideal T.mult T.boundary
        (selectedBoundaryCenter T.ideal T.mult T.boundary)
        (selected_boundary_center_smooth hBasic hT h) (selected_center_has_normal_crossings hBasic hT h)
        (selected_center_subset_order_locus hBasic hT h)
        (selected_center_pullback_factorization hBasic hT h)).toPrincipalization2 1
      (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine controlled_transform_monomial_at hBasic hT
      (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
      (selectedBoundaryCenter T.ideal T.mult T.boundary)
      (blowup2.proj_isBlowup _)
      (selected_boundary_center_smooth hBasic hT h)
      (selected_center_has_normal_crossings hBasic hT h)
      (selected_center_subset_order_locus hBasic hT h)
      (by
        rw [selected_center_support_eq_union hBasic hT h, selected_component_union_eq_sUnion])
      (divideByIdealPower (T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)))
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
          (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) T.mult)
      (pow_mul_residual_of_exists _ _ _ (selected_center_pullback_factorization hBasic hT h))
      x' hx'

private theorem first_blowup_dim_le (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (d : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    schemeDimNat (d.obj 1) ≤ T.dim := by
  have key := hBasic.stageProperty2 T hT.valid d.toPrincipalization2 1
    (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hlen)
  rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at key

theorem selected_blowup_dim_le (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    schemeDimNat (selectedBoundaryBlowup T).scheme ≤ T.dim :=
  first_blowup_dim_le hBasic hT
    (MarkedBlowupSequenceData.singleBlowupMarked T.structureMap2 T.ideal T.mult T.boundary
      (selectedBoundaryCenter T.ideal T.mult T.boundary)
      (selected_boundary_center_smooth hBasic hT h) (selected_center_has_normal_crossings hBasic hT h)
      (selected_center_subset_order_locus hBasic hT h)
      (selected_center_pullback_factorization hBasic hT h))
    (Nat.le_refl 1)

private theorem order_eq_off_exceptional (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : isBlowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    orderAt I' x' = orderAt T.ideal (π x') := by
  have h1 : stalkIdeal (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((mem_support_iff_stalk_ne_top _ _).2 hc)
  have h2 : stalkIdeal (T.ideal.comap π) x' = stalkIdeal I' x' := by
    rw [← hI', stalk_ideal_mul, stalk_ideal_pow, h1, one_pow, one_mul]
  have h3 : orderAt I' x' = orderAt (T.ideal.comap π) x' :=
    order_at_eq_of_stalk_eq h2.symm
  rw [h3]
  exact hBasic.blowupChartAt T hT.valid _ π Z hπ x'
    (by rw [exceptional_ideal_eq_comap]; exact hx') T.ideal

private theorem get_strict_transform_index {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = strictTransformIdeal π Z (L.get j) := by
  simp [transformedBoundary, List.get_eq_getElem, strict_transform_index_val, j.isLt]

private theorem get_exceptional_boundary_index {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (exceptionalBoundaryIndex π Z L) = Z.comap π := by
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformed_boundary_length2 π Z L
  have hg2 : (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = exceptionalIdeal π Z := by
    simp [transformedBoundary, List.get_eq_getElem]
  have hfin : exceptionalBoundaryIndex π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [exceptional_boundary_index_val]
  rw [hfin, hg2, exceptional_ideal_eq_comap]

private theorem strict_transform_index_injective {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (strictTransformIndex π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (transformedBoundary π Z L).length => (z : ℕ)) hij
  simpa [strict_transform_index_val] using h

private theorem strict_transform_index_strict_mono {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (strictTransformIndex π Z L) := by
  intro i j hij
  rw [Fin.lt_def, strict_transform_index_val, strict_transform_index_val]
  exact hij

private theorem sorted_indices_image_strict_transform {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    MonomialInvariant.sortedPositions (Finset.image (strictTransformIndex π Z L) S)
      = MonomialInvariant.sortedPositions S := by
  rw [MonomialInvariant.sortedVals_image_strictMono (strictTransformIndex π Z L)
    (strict_transform_index_strict_mono π Z L) S]
  simp only [strict_transform_index_val]
  rfl

private theorem image_original_indices_eq_erase {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) :
    Finset.image (strictTransformIndex π Z L) (originalBoundaryIndices π Z L J') = J'.erase (exceptionalBoundaryIndex π Z L) := by
  classical
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformed_boundary_length2 π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (mem_original_boundary_indices π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) = L.length := by
      rw [hc, exceptional_boundary_index_val]
    rw [strict_transform_index_val] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨hNonzero, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact hNonzero (Fin.val_injective (by rw [hc, exceptional_boundary_index_val]))
    have hlt : (i : ℕ) < L.length := by omega
    have hIndexEq : strictTransformIndex π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [strict_transform_index_val])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, hIndexEq⟩
    exact (mem_original_boundary_indices π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [hIndexEq]; exact hmem)

private theorem exponent_sum_lt_of_card_lt_min (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hFinalStandard : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < minBoundaryCardinality T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have hxSupp : x ∈ (↑(boundaryIntersectionIdeal T.boundary S).support : Set ↥T.scheme) :=
    mem_boundary_intersection_support T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := exists_boundary_component_through T.boundary S x hxSupp
  have hSplit23 : genericOrder T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    generic_order_eq_exponent_sum hBasic hT hC hxC U hxU a hFinalStandard
  have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [hSplit23]; exact_mod_cast hc⟩
  have hCardPos10 : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (min_boundary_cardinality_spec T.ideal T.mult T.boundary ⟨S.card, hCardPos10, S, C, hCandMem⟩).2.2
    S.card hCardPos10 S C hCandMem
  omega

private theorem exists_unselected_component_same_order (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (hDataZ : Z = componentUnionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)
      (selectedBoundaryComponents T.ideal T.mult T.boundary)
      (is_open_preimage_selected_sUnion hBasic hT))
    (hπ : isBlowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (transformedBoundary π Z T.boundary).length))
    (hnew : exceptionalBoundaryIndex π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ boundaryIntersectionComponents (transformedBoundary π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ boundaryIntersectionComponents T.boundary (originalBoundaryIndices π Z T.boundary J') ∧
        C ∉ selectedBoundaryComponents T.ideal T.mult T.boundary ∧
        genericOrder I' C' = genericOrder T.ideal C := by
  classical
  have hImageEq25 := (image_original_indices_eq_erase π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst hDataZ
  obtain ⟨hoff, C, hC, hClosureNotMem, -, hgen⟩ :=
    hBasic.resolutionSpec T hT.valid (selectedBoundaryIndices T.ideal T.mult T.boundary)
      (selectedBoundaryComponents T.ideal T.mult T.boundary)
      (selected_components_subset_components _ _ _)
      (is_open_preimage_selected_sUnion hBasic hT) X' π hπ
      (originalBoundaryIndices π _ T.boundary J') C' (by rw [hImageEq25]; exact hC')
      (boundary_component_is_irreducible hC').genericPoint
      (boundary_component_generic_point hC')
  refine ⟨C, hC, hClosureNotMem, ?_⟩
  have hMapGenericPoint : π (boundary_component_is_irreducible hC').genericPoint
      = (boundary_component_is_irreducible hC).genericPoint :=
    hgen _ (boundary_component_generic_point hC)
  rw [generic_order_boundary_component I' hC', generic_order_boundary_component T.ideal hC,
    ← hMapGenericPoint]
  refine order_eq_off_exceptional hBasic hT π _ hπ I' hI' _ ?_
  rw [exceptional_ideal_eq_comap] at hoff
  exact hoff

private theorem exceptional_component_order_bound (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (boundaryStepProblem T π q I'))
    (J' : Finset (Fin (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ boundaryIntersectionComponents (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary) J')
    (hSplit23 : (T.mult : ℕ∞) ≤ genericOrder I' C') :
    minBoundaryCardinality T.ideal T.mult T.boundary
        ≤ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card
          < minBoundaryCardinality T.ideal T.mult T.boundary →
        genericOrder I' C' < maxGenericOrder T.ideal T.mult T.boundary) := by
  classical
  have hGenericPointSource : IsGenericPoint (boundary_component_is_irreducible hC').genericPoint C' :=
    boundary_component_generic_point hC'
  have hGenMem : (boundary_component_is_irreducible hC').genericPoint ∈ C' := by
    have h0 : (boundary_component_is_irreducible hC').genericPoint ∈
        closure ({(boundary_component_is_irreducible hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [hGenericPointSource] at h0
  have hIdx8 : ∀ i : Fin (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (hBasic.component_subset_boundary_iff_mem (boundaryStepProblem T π q I') hT'.valid J' C' hC' i).2 hi
  have hGenSupp : (boundary_component_is_irreducible hC').genericPoint ∈
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π).support := by
    have h1 := hIdx8 _ hnew
    rw [get_exceptional_boundary_index] at h1
    exact h1 hGenMem
  have hImgSupp : π (boundary_component_is_irreducible hC').genericPoint ∈
      (selectedBoundaryCenter T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.mem_support_comap_iff.1 hGenSupp
  have hGenericImageSupport : π (boundary_component_is_irreducible hC').genericPoint ∈
      (↑(selectedBoundaryCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hImgSupp
  rw [selected_center_support_eq_union hBasic hT h, selected_component_union_eq_sUnion] at hGenericImageSupport
  obtain ⟨C₀, hC0Mem, hSpanMem⟩ := hGenericImageSupport
  have hGenericImageLocus : π (boundary_component_is_irreducible hC').genericPoint ∈ orderLocus T.ideal T.mult :=
    selected_center_subset_order_locus hBasic hT h hImgSupp
  obtain ⟨U, hU, a, hFinalStandard⟩ := hT.localBoundaryCondition _ hGenericImageLocus
  have hStepResult := generic_order_add_mult_on_exceptional hBasic hT h π q hπ I' hI' hT' hnew hC'
    U hU a hFinalStandard hC0Mem hSpanMem
  have hC0Mem2 : C₀ ∈ boundaryIntersectionComponents T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
    selected_components_subset_components _ _ _ hC0Mem
  have hOrderEqSum2 : genericOrder T.ideal C₀
      = ((∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    generic_order_eq_exponent_sum hBasic hT hC0Mem2 hSpanMem U hU a hFinalStandard
  have hOrderEqExponent : genericOrder T.ideal C₀ = maxGenericOrder T.ideal T.mult T.boundary :=
    ((mem_selected_boundary_components _ _ _ C₀).1 hC0Mem).2
  rw [hOrderEqSum2] at hStepResult
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨exponentSum, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at hStepResult
  have hOrderLtTop : genericOrder I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (exponentSum : ℕ∞)) ≤ ⊤) ?_)
    · rw [← hStepResult]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + exponentSum : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hOrderLtTop)
  have hnm : n + T.mult = S1 + exponentSum := by
    have hCastEq17 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + exponentSum : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact hStepResult
    exact_mod_cast hCastEq17
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact hSplit23
    exact_mod_cast hc3
  by_cases hk : (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card
      < minBoundaryCardinality T.ideal T.mult T.boundary
  · have hTransformedIndices : ∀ j ∈ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J',
        π (boundary_component_is_irreducible hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := hIdx8 _ ((mem_original_boundary_indices _ _ _ _ j).1 hj)
      rw [get_strict_transform_index] at h1
      have h2 : (boundary_component_is_irreducible hC').genericPoint ∈
          (strictTransformIdeal π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 hGenMem
      have h3 : (boundary_component_is_irreducible hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (comap_le_strict_transform_ideal π _ _) h2
      exact Scheme.IdealSheafData.mem_support_comap_iff.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact exponent_sum_lt_of_card_lt_min hBasic hT hU a hFinalStandard _ hTransformedIndices hk
    have hMaximizerCard : (selectedBoundaryIndices T.ideal T.mult T.boundary).card
        = minBoundaryCardinality T.ideal T.mult T.boundary := selected_boundary_indices_card hBasic hT h
    have hMaximizerIndices : ∀ j ∈ selectedBoundaryIndices T.ideal T.mult T.boundary,
        π (boundary_component_is_irreducible hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (component_subset_support_iff_mem hBasic hT hC0Mem2 j).2 hj hSpanMem
    obtain ⟨j₀, hjMemMaximizer, hjWitness⟩ : ∃ j₀ ∈ selectedBoundaryIndices T.ideal T.mult T.boundary,
        j₀ ∉ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : selectedBoundaryIndices T.ideal T.mult T.boundary
          ⊆ originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have hEraseSumLt : (∑ j ∈ (selectedBoundaryIndices T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine exponent_sum_lt_of_card_lt_min hBasic hT hU a hFinalStandard _
        (fun j hj => hMaximizerIndices j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem hjMemMaximizer
      omega
    have hsplit : (∑ j ∈ (selectedBoundaryIndices T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = exponentSum := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ hjMemMaximizer
    have hMultLeSum : T.mult ≤ ∑ j ∈ insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert hjWitness, ← hS1]
      omega
    have hGenericImageInsert : π (boundary_component_is_irreducible hC').genericPoint ∈
        (↑(boundaryIntersectionIdeal T.boundary (insert j₀ (originalBoundaryIndices π
          (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine mem_boundary_intersection_support T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact hMaximizerIndices _ hjMemMaximizer
      · exact hTransformedIndices _ hj2
    obtain ⟨C, hxC, hCSpec2⟩ :=
      exists_boundary_component_through T.boundary _ _ hGenericImageInsert
    have hOrderCEqSum : genericOrder T.ideal C
        = ((∑ j ∈ insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      generic_order_eq_exponent_sum hBasic hT hCSpec2 hxC U hU a hFinalStandard
    have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
        (insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, hCSpec2, by rw [hOrderCEqSum]; exact_mod_cast hMultLeSum⟩
    have hCardPos10 : 1 ≤ (insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have hMaximizerSpec := (min_boundary_cardinality_spec T.ideal T.mult T.boundary ⟨_, hCardPos10, _, _, hCandMem⟩).2.2
      _ hCardPos10 _ _ hCandMem
    have hInsertEq : (insert j₀ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← hOrderEqExponent, hOrderEqSum2, ← hS2]
    have hlt : n < exponentSum := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem selected_blowup_invariant_cases (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hCenterEq5 : selectedBoundaryCenter T.ideal T.mult T.boundary =
      componentUnionIdeal T.boundary (selectedBoundaryIndices T.ideal T.mult T.boundary)
        (selectedBoundaryComponents T.ideal T.mult T.boundary)
        (is_open_preimage_selected_sUnion hBasic hT))
    (hπ : isBlowup π (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (boundaryStepProblem T π q I'))
    (h' : minBoundaryCardinality I' T.mult
      (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    minBoundaryCardinality T.ideal T.mult T.boundary
        < minBoundaryCardinality I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ∨
      (minBoundaryCardinality T.ideal T.mult T.boundary
          = minBoundaryCardinality I' T.mult
            (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ∧
        (maxGenericOrder I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
            < maxGenericOrder T.ideal T.mult T.boundary ∨
          (maxGenericOrder T.ideal T.mult T.boundary
              = maxGenericOrder I' T.mult
                (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (MonomialInvariant.sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary))
              (MonomialInvariant.sortedPositions
                (selectedBoundaryIndices I' T.mult
                  (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (transformedBoundary π
        (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ boundaryIntersectionComponents (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ genericOrder I' C' → 1 ≤ J'.card →
      minBoundaryCardinality T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem hJSpec hCardPos10
    by_cases hnew : exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := exceptional_component_order_bound hBasic hT h π q hπ I' hI' hT' J' hnew hmem
        hJSpec
      have hCardErase := Finset.card_erase_of_mem hnew
      have hImageEq25 := image_original_indices_eq_erase π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary J'
      have hImageBound2 : (Finset.image (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
            (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')).card
          = (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (strict_transform_index_injective π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      rw [hImageEq25] at hImageBound2
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, hOrderEq2⟩ :=
        exists_unselected_component_same_order hBasic hT π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          hCenterEq5 hπ I' hI' J' hnew hmem
      have hImageEq25 := (image_original_indices_eq_erase π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have hImageBound2 : (Finset.image (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
            (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J')).card
          = (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (strict_transform_index_injective π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
      rw [hImageEq25] at hImageBound2
      have hCandMem : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J').card
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← hOrderEq2]; exact hJSpec⟩
      have hOneLeCard : 1 ≤ (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (min_boundary_cardinality_spec T.ideal T.mult T.boundary ⟨_, hOneLeCard, _, _, hCandMem⟩).2.2
        _ hOneLeCard _ _ hCandMem
      omega
  obtain ⟨J₁, C₁, hJ1Spec⟩ := exists_minimal_eligible_component I' T.mult
    (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) h'
  have hJ1Min : J₁.card = minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ boundaryIntersectionComponents (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ genericOrder I' C₁ := hJ1Spec
  obtain ⟨hCardEq2, hMemSelected, hOrderC1⟩ := hJ1Min
  have hOneLeJ1Card : 1 ≤ J₁.card := by
    rw [hCardEq2]
    exact Nat.pos_of_ne_zero h'
  have hMinCardLe : minBoundaryCardinality T.ideal T.mult T.boundary
      ≤ minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) := by
    rw [← hCardEq2]
    exact hA J₁ C₁ hMemSelected hOrderC1 hOneLeJ1Card
  rcases lt_or_eq_of_le hMinCardLe with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have hExistsC : ∃ C : Set ↥X',
      IsEligibleBoundaryComponent I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
          (minBoundaryCardinality I' T.mult
            (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
          (selectedBoundaryIndices I' T.mult
            (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) C ∧
        genericOrder I' C = maxGenericOrder I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) :=
    (selected_boundary_indices_spec hBasic hT' h').1
  obtain ⟨C', hComponentValid, hOrderBound5⟩ := hExistsC
  have hSelectedCard : (selectedBoundaryIndices I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)).card
        = minBoundaryCardinality I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ boundaryIntersectionComponents (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
        (selectedBoundaryIndices I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ genericOrder I' C' := hComponentValid
  obtain ⟨hPairMem6, hPairOrder, hPairMaximal⟩ := hSelectedCard
  by_cases hnew : exceptionalBoundaryIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary ∈
      selectedBoundaryIndices I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := exceptional_component_order_bound hBasic hT h π q hπ I' hI' hT' _ hnew hPairOrder
      hPairMaximal
    have hCardErase := Finset.card_erase_of_mem hnew
    have hImageEq25 := image_original_indices_eq_erase π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
      (selectedBoundaryIndices I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
    have hImageBound2 : (Finset.image (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (strict_transform_index_injective π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
    rw [hImageEq25] at hImageBound2
    have hMinCardNe : minBoundaryCardinality I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (selectedBoundaryIndices I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [hPairMem6]
      exact Nat.pos_of_ne_zero hMinCardNe
    have hOrigIndices2 : (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
        (selectedBoundaryIndices I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))).card
        < minBoundaryCardinality T.ideal T.mult T.boundary := by omega
    rw [← hOrderBound5]
    exact hx.2 hOrigIndices2
  · obtain ⟨C, hC, hClosureNotMem, hOrderEq2⟩ :=
      exists_unselected_component_same_order hBasic hT π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        hCenterEq5 hπ I' hI' _ hnew hPairOrder
    have hBoundaryCompat3 := (image_original_indices_eq_erase π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
      (selectedBoundaryIndices I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have hImageBound2 : (Finset.image (strictTransformIndex π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (strict_transform_index_injective π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
    rw [hBoundaryCompat3] at hImageBound2
    have hOrigIndices : (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
        (selectedBoundaryIndices I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))).card
        = minBoundaryCardinality T.ideal T.mult T.boundary := by
      rw [← hImageBound2, hPairMem6]
      exact heq.symm
    have hMultLeOrder : (T.mult : ℕ∞) ≤ genericOrder T.ideal C := by
      rw [← hOrderEq2]
      exact hPairMaximal
    have hSelected : IsEligibleBoundaryComponent T.ideal T.mult T.boundary
        (minBoundaryCardinality T.ideal T.mult T.boundary)
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
          (selectedBoundaryIndices I' T.mult
            (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨hOrigIndices, hC, hMultLeOrder⟩
    have hExponentEq : maxGenericOrder I' T.mult
        (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary)
        ≤ maxGenericOrder T.ideal T.mult T.boundary := by
      rw [← hOrderBound5, hOrderEq2]
      exact (exponent_r_spec hBasic hT h).2.1 _ _ hSelected
    rcases lt_or_eq_of_le hExponentEq with hLtOrEq | hLtOrEq
    · exact Or.inl hLtOrEq
    refine Or.inr ⟨hLtOrEq.symm, ?_⟩
    have hOrderCEqExp : genericOrder T.ideal C = maxGenericOrder T.ideal T.mult T.boundary := by
      rw [← hOrderEq2, hOrderBound5, hLtOrEq]
    have hMaximizingPair : AttainsMaxGenericOrder T.ideal T.mult T.boundary
        (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
          (selectedBoundaryIndices I' T.mult
            (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, hSelected, hOrderCEqExp⟩
    have hInvariant := (selected_boundary_indices_spec hBasic hT h).2 _ hMaximizingPair
    have hSortedEq : MonomialInvariant.sortedPositions (selectedBoundaryIndices I' T.mult
          (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
        = MonomialInvariant.sortedPositions
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← hBoundaryCompat3]
      exact sorted_indices_image_strict_transform π (selectedBoundaryCenter T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (MonomialInvariant.sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary))
        (MonomialInvariant.sortedPositions
          (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))))
      with hOrder8 | hMiddle | hOrder8
    · rw [hSortedEq]
      exact hOrder8
    · exfalso
      have hOrigIndicesEq : originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
            (selectedBoundaryIndices I' T.mult
              (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary))
          = selectedBoundaryIndices T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialInvariant.sortedPositions
              (originalBoundaryIndices π (selectedBoundaryCenter T.ideal T.mult T.boundary) T.boundary
                (selectedBoundaryIndices I' T.mult
                  (transformedBoundary π (selectedBoundaryCenter T.ideal T.mult T.boundary)
                    T.boundary))) := (MonomialInvariant.mem_sorted_positions_iff _ _).2 ⟨j, hj, rfl⟩
          rw [← hMiddle] at h1
          obtain ⟨hSum8, hj2, hValEq44⟩ := (MonomialInvariant.mem_sorted_positions_iff _ _).1 h1
          have hIdxEq4 : hSum8 = j := Fin.val_injective hValEq44
          rwa [hIdxEq4] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialInvariant.sortedPositions
              (selectedBoundaryIndices T.ideal T.mult T.boundary) :=
            (MonomialInvariant.mem_sorted_positions_iff _ _).2 ⟨j, hj, rfl⟩
          rw [hMiddle] at h1
          obtain ⟨hSum8, hj2, hValEq44⟩ := (MonomialInvariant.mem_sorted_positions_iff _ _).1 h1
          have hIdxEq4 : hSum8 = j := Fin.val_injective hValEq44
          rwa [hIdxEq4] at hj2
      apply hClosureNotMem
      refine (mem_selected_boundary_components _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, hOrderCEqExp⟩
      · exact selected_boundary_indices_card hBasic hT h
      · rw [← hOrigIndicesEq]
        exact hC
      · exact hMultLeOrder
    · exact absurd hOrder8 hInvariant

theorem selected_blowup_zero_or_progress (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0) :
    minBoundaryCardinality (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
        (selectedBoundaryBlowup T).boundary = 0 ∨
      MonomialInvariant.Invariant3.LexLT (MonomialInvariant.ofIdeal T.ideal T.mult T.boundary)
        (MonomialInvariant.ofIdeal (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
          (selectedBoundaryBlowup T).boundary) := by
  classical
  by_cases h' : minBoundaryCardinality (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
      (selectedBoundaryBlowup T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : MonomialInvariant.IsMonomialOnOrderLocus
      (boundaryStepProblem T (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
        (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary) ≫ T.structureMap2)
        (divideByIdealPower (T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)))
          ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
            (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) T.mult)) :=
    selected_blowup_is_monomial hBasic hT h
  have hI' : ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
        (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) ^ T.mult *
      divideByIdealPower (T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)))
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
          (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)) :=
    pow_mul_residual_of_exists _ _ _ (selected_center_pullback_factorization hBasic hT h)
  exact selected_blowup_invariant_cases hBasic hT h
    (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
    (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary) ≫ T.structureMap2)
    (selected_center_eq_union_ideal hBasic hT h) (blowup2.proj_isBlowup _) _ hI' hT' h'

noncomputable def maxOrderBoundaryPairCount (T : ResolutionProblem.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsEligibleBoundaryComponent T.ideal T.mult T.boundary (minBoundaryCardinality T.ideal T.mult T.boundary) p.1 p.2 ∧
        genericOrder T.ideal p.2 = maxGenericOrder T.ideal T.mult T.boundary}.ncard

noncomputable def monomialDescentMeasure (D : ℕ) (T : ResolutionProblem.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - minBoundaryCardinality T.ideal T.mult T.boundary,
    toLex ((maxGenericOrder T.ideal T.mult T.boundary).toNat, maxOrderBoundaryPairCount T))

private theorem enat_to_nat_lt_of_lt_of_ne_top {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem monomial_measure_lt_of_cases {D : ℕ} {T1 nextProblem : ResolutionProblem.{u}}
    (hMarked :
      D - minBoundaryCardinality T1.ideal T1.mult T1.boundary
          < D - minBoundaryCardinality nextProblem.ideal nextProblem.mult nextProblem.boundary ∨
        (D - minBoundaryCardinality T1.ideal T1.mult T1.boundary
            = D - minBoundaryCardinality nextProblem.ideal nextProblem.mult nextProblem.boundary ∧
          ((maxGenericOrder T1.ideal T1.mult T1.boundary).toNat
              < (maxGenericOrder nextProblem.ideal nextProblem.mult nextProblem.boundary).toNat ∨
            ((maxGenericOrder T1.ideal T1.mult T1.boundary).toNat
                = (maxGenericOrder nextProblem.ideal nextProblem.mult nextProblem.boundary).toNat ∧
              maxOrderBoundaryPairCount T1 < maxOrderBoundaryPairCount nextProblem)))) :
    monomialDescentMeasure D T1 < monomialDescentMeasure D nextProblem := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen hMarked

theorem selected_blowup_measure_lt (hBasic : BoundaryIntersectionHypotheses.{u}) {D : ℕ} {T : ResolutionProblem.{u}}
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    (hD : schemeDimNat T.scheme ≤ D)
    (h' : minBoundaryCardinality (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
      (selectedBoundaryBlowup T).boundary ≠ 0) :
    monomialDescentMeasure D (selectedBoundaryBlowup T) < monomialDescentMeasure D T := by
  classical
  have hTransformValid : MonomialInvariant.IsMonomialOnOrderLocus (selectedBoundaryBlowup T) :=
    selected_blowup_is_monomial hBasic hT h
  have hRightCase := (selected_blowup_zero_or_progress hBasic hT h).resolve_left h'
  have hInvariant13 :
      minBoundaryCardinality T.ideal T.mult T.boundary
          < minBoundaryCardinality (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
              (selectedBoundaryBlowup T).boundary ∨
        (minBoundaryCardinality T.ideal T.mult T.boundary
            = minBoundaryCardinality (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
                (selectedBoundaryBlowup T).boundary ∧
          (maxGenericOrder (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
                (selectedBoundaryBlowup T).boundary
              < maxGenericOrder T.ideal T.mult T.boundary ∨
            (maxGenericOrder T.ideal T.mult T.boundary
                = maxGenericOrder (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
                    (selectedBoundaryBlowup T).boundary ∧
              List.Lex (· < ·)
                (MonomialInvariant.sortedPositions (selectedBoundaryIndices T.ideal T.mult T.boundary))
                (MonomialInvariant.sortedPositions
                  (selectedBoundaryIndices (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
                    (selectedBoundaryBlowup T).boundary))))) := hRightCase
  refine monomial_measure_lt_of_cases ?_
  rcases hInvariant13 with hrank | ⟨hrank, hOthersMem⟩
  · left
    obtain ⟨J, C, hCandMem⟩ :=
      exists_minimal_eligible_component (selectedBoundaryBlowup T).ideal (selectedBoundaryBlowup T).mult
        (selectedBoundaryBlowup T).boundary h'
    unfold IsEligibleBoundaryComponent at hCandMem
    obtain ⟨hcard, hMem, -⟩ := hCandMem
    have hlt : J.card < schemeDimNat (selectedBoundaryBlowup T).scheme :=
      hBasic.resolutionData (selectedBoundaryBlowup T) hTransformValid.valid J ⟨C, hMem⟩
    have hdim : schemeDimNat (selectedBoundaryBlowup T).scheme ≤ D :=
      le_trans (selected_blowup_dim_le hBasic hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases hOthersMem with hCase | ⟨hCase, hpos⟩
    · left
      exact enat_to_nat_lt_of_lt_of_ne_top hCase (exponent_r_spec hBasic hT h).2.2.2.ne
    · right
      refine ⟨by rw [hCase], ?_⟩
      exact maximizing_boundary_pairs_ncard_lt hBasic hT h
        (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))
        (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary) ≫ T.structureMap2)
        (blowup2.proj_isBlowup _)
        (divideByIdealPower (T.ideal.comap (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)))
          ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap
            (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary))) T.mult)
        (pow_mul_residual_of_exists _ _ _ (selected_center_pullback_factorization hBasic hT h))
        hTransformValid h' hrank.symm hCase.symm

private theorem flat_base_change_blowup_transforms {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (hDataZ : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap g) L) L')
    (hIdx8 : ∃ J : (blowup2 Z).IdealSheafData,
      (Z.comap (blowup2.proj Z)) ^ m * J = I.comap (blowup2.proj Z))
    (hUnitRelation : ∃ J : (blowup2 Z').IdealSheafData,
      (Z'.comap (blowup2.proj Z')) ^ m * J = (I.comap g).comap (blowup2.proj Z'))
    (hBC : isBlowup (CategoryTheory.Limits.pullback.snd (blowup2.proj Z) g) (Z.comap g)) :
    ∃ φ : blowup2 Z' ⟶ blowup2 Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ blowup2.proj Z = blowup2.proj Z' ≫ g ∧
        divideByIdealPower ((I.comap g).comap (blowup2.proj Z')) (Z'.comap (blowup2.proj Z')) m =
            (divideByIdealPower (I.comap (blowup2.proj Z)) (Z.comap (blowup2.proj Z)) m).comap φ ∧
          ResolutionProblem.BoundaryEquiv
            (List.map (fun D => D.comap φ) (transformedBoundary (blowup2.proj Z) Z L))
            (transformedBoundary (blowup2.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (blowup2 Z) :=
    noetherian_of_blowup (blowup2.proj_isBlowup Z)
  have : AlgebraicGeometry.IsNoetherian (blowup2 Z') :=
    noetherian_of_blowup (blowup2.proj_isBlowup Z')
  have hProjComap : isBlowup (blowup2.proj Z') (Z.comap g) := by
    rw [← hDataZ]
    exact blowup2.proj_isBlowup Z'
  obtain ⟨e, hsnd⟩ := hProjComap.exists_iso_over_base hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : blowup2 Z' ⟶ blowup2 Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (blowup2.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ blowup2.proj Z = blowup2.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (blowup2.proj Z') (blowup2.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (blowup2.proj Z)).comap φ = Z'.comap (blowup2.proj Z') := by
    have h1 : (Z.comap (blowup2.proj Z)).comap φ = (Z.comap g).comap (blowup2.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← hDataZ]
  have hI : (I.comap (blowup2.proj Z)).comap φ = (I.comap g).comap (blowup2.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (blowup2.proj Z)) ^ m *
        divideByIdealPower (I.comap (blowup2.proj Z)) (Z.comap (blowup2.proj Z)) m = I.comap (blowup2.proj Z) :=
      pow_mul_residual_of_exists _ _ _ hIdx8
    have hCastEq17 : (Z'.comap (blowup2.proj Z')) ^ m *
        divideByIdealPower ((I.comap g).comap (blowup2.proj Z')) (Z'.comap (blowup2.proj Z')) m =
          (I.comap g).comap (blowup2.proj Z') := pow_mul_residual_of_exists _ _ _ hUnitRelation
    have hc3 : (Z'.comap (blowup2.proj Z')) ^ m *
        (divideByIdealPower (I.comap (blowup2.proj Z)) (Z.comap (blowup2.proj Z)) m).comap φ =
          (I.comap g).comap (blowup2.proj Z') := by
      have h4 := congrArg (fun J : (blowup2 Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, hF, hI]
        using h4
    exact (((blowup2.proj_isBlowup Z').isCartier_comap).pow m).mul_left_cancel2
      (hCastEq17.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (strictTransformIdeal (blowup2.proj Z) Z D).comap φ =
        strictTransformIdeal (blowup2.proj Z') Z' (D.comap g) := by
      intro D
      have hD := strictTransform_comap_flat (blowup2.proj Z) g
        (blowup2.proj Z') φ hsq Z D (blowup2.proj_isBlowup Z)
      rw [← hDataZ] at hD
      exact hD
    have hExcComap : (exceptionalIdeal (blowup2.proj Z) Z).comap φ =
        exceptionalIdeal (blowup2.proj Z') Z' := by
      rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap]
      exact hF
    have htop : strictTransformIdeal (blowup2.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := comap_le_strict_transform_ideal (blowup2.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have hBoundaryComap : List.map (fun D => D.comap φ) (List.map (strictTransformIdeal (blowup2.proj Z) Z) L) =
        List.map (strictTransformIdeal (blowup2.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [transformedBoundary, List.map_append, List.map_cons, List.map_nil, hBoundaryComap, hExcComap]
    exact MonomialInvariant.boundary_equiv_append
      (ResolutionProblem.BoundaryEquiv.map (strictTransformIdeal (blowup2.proj Z') Z') htop hL)
      (MonomialInvariant.boundary_equiv_refl _)

theorem selected_blowup_flat_base_change (hBasic : BoundaryIntersectionHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (h : minBoundaryCardinality T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.pullbackOverField Y k' q g).scheme.IdealSheafData}
    (hSnc3 : ResolutionProblem.BoundaryEquiv (T.pullbackOverField Y k' q g).boundary E')
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus ((T.pullbackOverField Y k' q g).withBoundary E'))
    (h' : minBoundaryCardinality ((T.pullbackOverField Y k' q g).withBoundary E').ideal
        ((T.pullbackOverField Y k' q g).withBoundary E').mult
        ((T.pullbackOverField Y k' q g).withBoundary E').boundary ≠ 0)
    (hInvariant29 : MonomialInvariant.BoundaryPullbackHypotheses T Y k' q g)
    (hInvariantBaseChange : minBoundaryCardinality (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = minBoundaryCardinality T.ideal T.mult T.boundary)
    (hMaxOrderBaseChange : maxGenericOrder (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary = maxGenericOrder T.ideal T.mult T.boundary)
    (hMaxPair : selectedBoundaryIndices (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
        (T.pullbackOverField Y k' q g).boundary =
      Finset.image (MonomialInvariant.toFieldPullbackIndex T Y k' q g)
        (selectedBoundaryIndices T.ideal T.mult T.boundary)) :
    ∃ g' : (selectedBoundaryBlowup ((T.pullbackOverField Y k' q g).withBoundary E')).scheme ⟶
        (selectedBoundaryBlowup T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary) =
            blowup2.proj (selectedBoundaryCenter ((T.pullbackOverField Y k' q g).withBoundary E').ideal
              ((T.pullbackOverField Y k' q g).withBoundary E').mult
              ((T.pullbackOverField Y k' q g).withBoundary E').boundary) ≫ g ∧
          (selectedBoundaryBlowup ((T.pullbackOverField Y k' q g).withBoundary E')).ideal =
              (selectedBoundaryBlowup T).ideal.comap g' ∧
            ResolutionProblem.BoundaryEquiv
              ((selectedBoundaryBlowup T).pullbackOverField
                  (selectedBoundaryBlowup ((T.pullbackOverField Y k' q g).withBoundary E')).scheme k'
                  (selectedBoundaryBlowup ((T.pullbackOverField Y k' q g).withBoundary E')).structureMap2
                  g').boundary
              (selectedBoundaryBlowup ((T.pullbackOverField Y k' q g).withBoundary E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.is_noetherian
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.is_noetherian
  have hInvPullback : MonomialInvariant.IsMonomialOnOrderLocus (T.pullbackOverField Y k' q g) :=
    MonomialInvariant.replace_boundary_of_equiv hBasic
      ((T.pullbackOverField Y k' q g).withBoundary E') hT' (T.pullbackOverField Y k' q g).boundary hSnc3.symm
  have hCenterPullback : selectedBoundaryCenter (T.pullbackOverField Y k' q g).ideal (T.pullbackOverField Y k' q g).mult
      (T.pullbackOverField Y k' q g).boundary = (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g :=
    MonomialInvariant.field_pullback_center_of_invariants_eq hBasic T Y k' q g hT hInvPullback hInvariant29 hInvariantBaseChange hMaxOrderBaseChange
      hMaxPair
  have hDataZ : selectedBoundaryCenter ((T.pullbackOverField Y k' q g).withBoundary E').ideal
      ((T.pullbackOverField Y k' q g).withBoundary E').mult
      ((T.pullbackOverField Y k' q g).withBoundary E').boundary =
      (selectedBoundaryCenter T.ideal T.mult T.boundary).comap g :=
    ((MonomialInvariant.centerIdeal_eq_of_boundary_equiv (T.pullbackOverField Y k' q g).ideal
      (T.pullbackOverField Y k' q g).mult hSnc3).symm).trans hCenterPullback
  have hL : ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap g) T.boundary) E' := hSnc3
  have hBC : isBlowup (CategoryTheory.Limits.pullback.snd
      (blowup2.proj (selectedBoundaryCenter T.ideal T.mult T.boundary)) g)
      ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap g) :=
    (blowup2.proj_isBlowup (selectedBoundaryCenter T.ideal T.mult T.boundary)).pullback_snd_of_flat g
  obtain ⟨φ, hPhiIso, hcomm, hIdealEq, hBounded⟩ :=
    flat_base_change_blowup_transforms g (selectedBoundaryCenter T.ideal T.mult T.boundary)
      (selectedBoundaryCenter ((T.pullbackOverField Y k' q g).withBoundary E').ideal
        ((T.pullbackOverField Y k' q g).withBoundary E').mult
        ((T.pullbackOverField Y k' q g).withBoundary E').boundary) hDataZ T.ideal T.mult T.boundary E' hL
      (selected_center_pullback_factorization hBasic hT h)
      (selected_center_pullback_factorization hBasic hT' h') hBC
  exact ⟨φ, hPhiIso, hcomm, hIdealEq, hBounded⟩

end SchemeGeometry

end
