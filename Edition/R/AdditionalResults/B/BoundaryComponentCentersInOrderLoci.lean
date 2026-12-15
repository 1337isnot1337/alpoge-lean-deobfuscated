/- Reading edition
Shows that boundary components selected inside the order locus form a smooth normal
crossings center whose multiplicity power divides the original ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.C.ClopenSubschemesAndOpenBlowupRestriction
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.T.TrivialBoundaryDivisorRemoval
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem noetherian_space_boundary_subscheme (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.is_noetherian
  have hClosedEmb := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact hClosedEmb.toIsEmbedding.toIsInducing.noetherianSpace

abbrev boundaryComponentsInOrderLocus2 (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}

theorem is_closed_boundary_components (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (boundaryComponentsInOrderLocus2 T j hj) := by
  have := noetherian_space_boundary_subscheme T hV j hj
  exact TopologicalSpace.NoetherianSpace.is_closed_connected_component_subset
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult)

theorem boundary_component_ideal_of_open2 (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundaryComponentsInOrderLocus2 T j hj)) :
    BoundaryStepCompatibility.boundaryComponentIdeal T j hj =
      subschemeOpenIdeal (T.boundary.get ⟨j, hj⟩) ⟨boundaryComponentsInOrderLocus2 T j hj, h⟩ :=
  BoundaryStepCompatibility.boundaryComponentIdeal_of_open T j hj h

theorem boundary_component_ideal_of_not_open2 (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundaryComponentsInOrderLocus2 T j hj)) :
    BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ :=
  BoundaryStepCompatibility.boundaryComponentIdeal_of_not_open T j hj h

theorem boundary_entry_smooth_cartier (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsSmoothEffectiveCartierDivisor T.structureMap2 (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((simple_normal_crossings_iff T.structureMap2 T.boundary).1 hV.hChart8).1 _ hmem

theorem boundary_support_subset_order_locus (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme)) ⊆ orderLocus T.ideal T.mult := by
  by_cases h : IsOpen (boundaryComponentsInOrderLocus2 T j hj)
  · have hClosed : IsClosed (((⟨boundaryComponentsInOrderLocus2 T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := is_closed_boundary_components T hV j hj
    rw [boundary_component_ideal_of_open2 T j hj h,
      subscheme_open_support_eq_image (T.boundary.get ⟨j, hj⟩) ⟨boundaryComponentsInOrderLocus2 T j hj, h⟩ hClosed]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [boundary_component_ideal_of_not_open2 T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [mem_support_iff_stalk_ne_top] at hx'
    exact absurd (stalk_ideal_top x) hx'

theorem smooth_boundary_component (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).subschemeι ≫ T.structureMap2) := by
  have hSmooth4 : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  by_cases h : IsOpen (boundaryComponentsInOrderLocus2 T j hj)
  · have hSmooth : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
      ((smooth_effective_cartier_divisor_iff T.structureMap2 (T.boundary.get ⟨j, hj⟩)).1
        (boundary_entry_smooth_cartier T hV j hj)).2
    rw [boundary_component_ideal_of_open2 T j hj h]
    exact smooth_clopen_subscheme (T.boundary.get ⟨j, hj⟩)
      ⟨boundaryComponentsInOrderLocus2 T j hj, h⟩ (is_closed_boundary_components T hV j hj) T.structureMap2
  · rw [boundary_component_ideal_of_not_open2 T j hj h]
    exact ((smooth_effective_cartier_divisor_iff T.structureMap2 (⊤ : T.scheme.IdealSheafData)).1
      (smooth_divisor_top T.structureMap2)).2

theorem exists_boundary_component_chart (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart T.structureMap2 U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        restrictIdeal2 (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        restrictIdeal2 (T.boundary.get ⟨i, hi⟩) U = c.coordinateIdeal {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      restrictIdeal2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) U = c.coordinateIdeal {b} := by
  classical
  by_cases hopen : IsOpen (boundaryComponentsInOrderLocus2 T j hj)
  · have hClosed2 : IsClosed (boundaryComponentsInOrderLocus2 T j hj) := is_closed_boundary_components T hV j hj
    have hpre : BoundaryStepCompatibility.boundaryComponentIdeal T j hj =
        subschemeOpenIdeal (T.boundary.get ⟨j, hj⟩)
          (⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      boundary_component_ideal_of_open2 T j hj hopen
    have h1 : x ∈ ((subschemeOpenIdeal (T.boundary.get ⟨j, hj⟩)
        (⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [subscheme_open_support_eq_image (T.boundary.get ⟨j, hj⟩)
      (⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) hClosed2] at h1
    obtain ⟨U₀, hU0, hU₀⟩ := exists_open_preimage_le_of_mem_image (T.boundary.get ⟨j, hj⟩)
      (⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, hU1, n, c, a, hinj, hnone, hsome⟩ :=
      (((simple_normal_crossings_iff T.structureMap2 T.boundary).1 hV.hChart8).2 x).exists_adapted_coordinates
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨hU0, hU1⟩
    have hPreimageLe : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have hRestrictEq : restrictIdeal2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (U₀ ⊓ U₁) =
        restrictIdeal2 (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact restrict_clopen_ideal_of_preimage_le _ _ hClosed2 _ hPreimageLe
    have haNeNone : a j ≠ none := by
      intro haj
      have h2 : restrictIdeal2 (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : restrictIdeal2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [hRestrictEq]
        exact restrict_ideal_top_of_le _ hUle h2
      exact not_mem_support_of_restrict_ideal_eq_top _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) haNeNone
    refine ⟨U₀ ⊓ U₁, hxU, n, c.restrict2 hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine restrict_ideal_top_of_le _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine restrict_coordinate_ideal_of_le hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [hRestrictEq]
      refine restrict_coordinate_ideal_of_le hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [boundary_component_ideal_of_not_open2 T j hj hopen] at hx
    exact (mem_support_iff_stalk_ne_top (⊤ : T.scheme.IdealSheafData) x).1 hx
      (stalk_ideal_top x)

theorem boundary_component_is_cartier (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    isEffectiveCartierIdeal (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) := by
  have hSmooth4 : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  by_cases h : IsOpen (boundaryComponentsInOrderLocus2 T j hj)
  · rw [boundary_component_ideal_of_open2 T j hj h]
    exact clopen_ideal_locally_regular_principal (T.boundary.get ⟨j, hj⟩)
      ⟨boundaryComponentsInOrderLocus2 T j hj, h⟩ (is_closed_boundary_components T hV j hj)
      (((smooth_effective_cartier_divisor_iff T.structureMap2 (T.boundary.get ⟨j, hj⟩)).1
        (boundary_entry_smooth_cartier T hV j hj)).1)
  · rw [boundary_component_ideal_of_not_open2 T j hj h]
    exact ((smooth_effective_cartier_divisor_iff T.structureMap2 (⊤ : T.scheme.IdealSheafData)).1
      (smooth_divisor_top T.structureMap2)).1

theorem boundary_component_normal_crossings (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    CenterHasNormalCrossings T.structureMap2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) T.boundary := by
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hInj⟩ :=
    exists_boundary_component_chart T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, hInj⟩
  · intro i hi i' hi' t hti hEq
    exact hinj i i' hi hi' t hti hEq
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem identity_is_boundary_blowup (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) :=
  isBlowup_id_of_isCartier _ (boundary_component_is_cartier T hV j hj)

theorem boundary_component_pow_dvd_ideal (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal := by
  have := hV.is_noetherian
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have hle : T.ideal ≤ BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult :=
    le_center_pow_of_order_locus T.structureMap2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) T.ideal T.boundary
      (boundary_component_normal_crossings T hV j hj) T.mult (boundary_support_subset_order_locus T hV j hj)
  exact isEffectiveCartierIdeal.exists_mul_eq_of_le
    ((boundary_component_is_cartier T hV j hj).pow T.mult) hle

theorem all_boundary_supports_in_order_locus :
    ∀ (T : ResolutionProblem.{u}) (_ : T.Valid3) (j : ℕ) (hj : j < T.boundary.length),
      (((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme)) ⊆
        orderLocus T.ideal T.mult :=
  fun T hV j hj => boundary_support_subset_order_locus T hV j hj

theorem all_boundary_identity_blowups :
    ∀ (T : ResolutionProblem.{u}) (_ : T.Valid3) (j : ℕ) (hj : j < T.boundary.length),
      isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) :=
  fun T hV j hj => identity_is_boundary_blowup T hV j hj

theorem all_boundary_components_smooth :
    ∀ (T : ResolutionProblem.{u}) (_ : T.Valid3) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).subschemeι ≫ T.structureMap2) :=
  fun T hV j hj => smooth_boundary_component T hV j hj

theorem all_boundary_centers_normal_crossings :
    ∀ (T : ResolutionProblem.{u}) (_ : T.Valid3) (j : ℕ) (hj : j < T.boundary.length),
      CenterHasNormalCrossings T.structureMap2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) T.boundary :=
  fun T hV j hj => boundary_component_normal_crossings T hV j hj

theorem boundary_pow_dvd_of_order_bound :
    ∀ (T : ResolutionProblem.{u}) (_ : T.Valid3)
      (_ : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => boundary_component_pow_dvd_ideal T hV j hj

end SchemeGeometry

end
