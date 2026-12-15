/- Reading edition
Shows that the boundary step of a standard resolution problem factors the ideal as a
boundary power times a transform, and that the resulting boundary problem stays standard
when the boundary ideal is proper.
-/

import Mathlib
import R.AdditionalResults.C.ClopenSubschemesAndOpenBlowupRestriction
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.O.OrderGapFromIteratedIdealPowerBounds
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.I.IdentityBlowupBoundaryDecomposition
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.S.StandardBoundaryProblemOfUnitIdeal
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.S.SmoothSchemeComponentsDisjoint
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem order_at_le_mult (T : ResolutionProblem.{u}) (hOrderBounded2 : T.OrderBoundedByMult) (x : ↥T.scheme) :
    orderAt T.ideal x ≤ (T.mult : ℕ∞) := hOrderBounded2 x

private theorem iterated_power_bound_of_diff_condition (T : ResolutionProblem.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2) (hDiffPower2 : T.DifferentialPowerCondition h) :
    IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult := hDiffPower2

private theorem map_mem_support_of_mem_support_comap2 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem boundary_components_pairwise_disjoint (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.locallyOfFiniteType
  have := hV.smooth
  have hSmooth31 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    ((smooth_effective_cartier_divisor_iff T.structureMap2 (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_entry_smooth_cartier T hV j hj)).2
  have h := smooth_components_disjoint
  unfold SmoothComponentsDisjoint at h
  exact h T.base _ _ hSmooth31

private theorem boundary_power_mul_transform_eq_ideal (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj = T.ideal := by
  have hex : ∃ B, BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * B = T.ideal :=
    boundary_component_pow_dvd_ideal T hV j hj
  have h := pow_mul_residual_of_exists T.ideal (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) T.mult hex
  simpa [BoundaryStepCompatibility.identityBlowupTransformIdeal, exceptionalIdeal_id,
    Scheme.IdealSheafData.comap_id] using h

theorem transform_restrict_support_no_component (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hOrderBounded2 : T.OrderBoundedByMult) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (j : ℕ)
    (hj : j < T.boundary.length) :
    SupportContainsNoComponent
      ((BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.locallyOfFiniteType
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherian_space_boundary_subscheme T hV j hj
  have hFactorization : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult *
      BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj = T.ideal := boundary_power_mul_transform_eq_ideal T hV j hj
  have horder : ∀ x : ↥T.scheme, orderAt T.ideal x =
      (T.mult : ℕ∞) * orderAt (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) x +
        orderAt (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) x := by
    intro x
    rw [← hFactorization, order_at_mul T.base T.structureMap2, order_at_pow T.base T.structureMap2]
  rw [support_contains_no_component_iff]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases hMem147 : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ orderLocus T.ideal T.mult
  · have hsep := boundary_components_pairwise_disjoint T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      connectedComponent_subset_of_disjoint hsep hC hx
    have hxMem : x ∈ boundaryComponentsInOrderLocus2 T j hj := by
      intro z hz
      exact hMem147 z (hcc hz)
    have hopen : IsOpen (boundaryComponentsInOrderLocus2 T j hj) := is_open_boundary_components_standard T hV j hj
    have hClosed : IsClosed (boundaryComponentsInOrderLocus2 T j hj) := is_closed_boundary_components T hV j hj
    have hxSupp : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support := by
      rw [boundary_component_ideal_of_open2 T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((subschemeOpenIdeal (T.boundary.get ⟨j, hj⟩)
            ⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [subscheme_open_support_eq_image _ _ hClosed]
        exact ⟨x, hxMem, rfl⟩
      exact hmem
    have hxTransSupp : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj).support :=
      map_mem_support_of_mem_support_comap2 _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ orderAt (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (one_le_order_at_iff_mem_support _ _).mpr hxTransSupp
    have h2 : (1 : ℕ∞) ≤ orderAt (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (one_le_order_at_iff_mem_support _ _).mpr hxSupp
    have h3 : (T.mult : ℕ∞) + 1 ≤ orderAt T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * orderAt (BoundaryStepCompatibility.boundaryComponentIdeal        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            orderAt (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = orderAt T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : orderAt T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      order_at_le_mult T hOrderBounded2 _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have hSuccLe : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at hMem147
    obtain ⟨y, hyMem, hy⟩ := hMem147
    have hy0 : orderAt T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases order_eq_zero_or_mult_le T.base T.structureMap2 T.ideal T.mult
        (iterated_power_bound_of_diff_condition T hV.locallyOfFiniteType hDiffPower2)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((mem_order_locus_iff T.ideal T.mult _).mpr h) hy
    have hle : orderAt (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have hOrderZero : orderAt (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj).support :=
      map_mem_support_of_mem_support_comap2 _ _ (hsub hyMem)
    rw [← one_le_order_at_iff_mem_support, hOrderZero] at hmem
    simp at hmem

theorem boundary_problem_nonTop_isStandard (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hOrderBounded2 : T.OrderBoundedByMult) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (j : ℕ)
    (hj : j < T.boundary.length) (hNeTop12 : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤) :
    (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 := by
  have := hV.charZero
  have := hV.locallyOfFiniteType
  have := hV.valid6
  have := hV.smooth
  have hSmooth31 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    ((smooth_effective_cartier_divisor_iff T.structureMap2 (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_entry_smooth_cartier T hV j hj)).2
  have := hSmooth31
  have hLocFinType : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) := inferInstance
  exact
    { charZero := hV.charZero
      locallyOfFiniteType := hLocFinType
      ideal_ne_zero := transform_restrict_support_no_component T hV hOrderBounded2 hDiffPower2 j hj
      one_le_mult := hV.one_le_mult
      valid6 := hqc
      smooth := hSmooth31
      hChart8 := IdentityBlowupBoundaryGeometry.restricted_identity_boundary_snc T hV j hj }

end BoundaryStepCompatibility

end SchemeGeometry

end
