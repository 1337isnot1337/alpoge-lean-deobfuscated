/- Reading edition
Shows that a boundary component ideal is the unit ideal when the multiplicity is one and
the ambient ideal comes from a standard problem on that component.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.C.ClopenSubschemesAndOpenBlowupRestriction
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.S.StandardBoundaryProblemOfUnitIdeal
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

theorem boundary_ideal_top_of_pushforward_one
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (hNormalCrossings3 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).Valid3)
    (hIdealEq15 : T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ := by
  by_cases h : IsOpen (boundaryComponentsInOrderLocus2 T j hj)
  · have hnz : SupportContainsNoComponent J := hNormalCrossings3.ideal_ne_zero
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [hIdealEq15]
      exact comap_map_of_closed_immersion _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (one_le_order_at_iff_mem_support T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := order_at_le_order_at_comap (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (one_le_order_at_iff_mem_support J y).mp (le_trans h1 h2)
    have hempty : boundaryComponentsInOrderLocus2 T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, hCPreirreducible, hxC, hCMaximal⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have hxMemC : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, hxMemC⟩, hCPreirreducible⟩, fun u hu hCSubU => le_of_eq (hCMaximal u hu.2 hCSubU)⟩
      refine hnz C hC ?_
      intro y hyMem
      have hyc : y ∈ connectedComponent x :=
        hCPreirreducible.isPreconnected.subset_connectedComponent hxMemC hyMem
      have h1 := hx hyc
      rw [hm] at h1
      have hImageMemLocus : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ orderLocus T.ideal 1 := h1
      exact hsub y ((mem_order_locus_one_iff T.ideal _).mp hImageMemLocus)
    rw [boundary_component_ideal_of_open2 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty,
      subscheme_open_support_eq_image (T.boundary.get ⟨j, hj⟩) ⟨boundaryComponentsInOrderLocus2 T j hj, h⟩
        (is_closed_boundary_components T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact boundary_component_ideal_of_not_open2 T j hj h

end BoundaryStepCompatibility

end SchemeGeometry

end
