/- Reading edition
Defines the set of boundary points whose connected component lies in the order locus and
describes the boundary component ideal as a kernel when this set is open, and as the unit
ideal otherwise.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem le_ker_comp_subschemeInclusion {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev orderLocusComponentSet (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' SchemeGeometry.orderLocus T.ideal T.mult}

abbrev orderLocusComponentOpens (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (orderLocusComponentSet T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨orderLocusComponentSet T j hj, h⟩

theorem one_le_mult_of_isStandard (T : ResolutionProblem.{u}) (hV : T.Valid3) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem boundary_comap_smoothCartier (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.Resolution3) :
    IsSmoothEffectiveCartierDivisor (s.stageStructureMap 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : IsSmoothEffectiveCartierDivisor T.structureMap2 (T.boundary.get ⟨j, hj⟩) :=
    ((simple_normal_crossings_iff T.structureMap2 T.boundary).1 hV.hChart8).1 _ hmem
  rw [MarkedBlowupSequence.stageStructureMap_zero]
  exact CenterIsoTransport.smooth_cartier_divisor_comap_iso T.structureMap2 s.toBlowupSequence2.isoZero _ hD

theorem boundaryComponentIdeal_of_isOpen (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (orderLocusComponentSet T j hj)) :
    boundaryComponentIdeal T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((orderLocusComponentOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundary_component_ideal_of_open T j hj h

theorem boundaryComponentIdeal_of_not_isOpen (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (orderLocusComponentSet T j hj)) :
    boundaryComponentIdeal T j hj = ⊤ :=
  boundary_component_ideal_of_not_open T j hj h

theorem boundaryComponentIdeal_support_subset (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (orderLocusComponentSet T j hj)
  · rw [boundaryComponentIdeal_of_isOpen T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (le_ker_comp_subschemeInclusion (T.boundary.get ⟨j, hj⟩) (orderLocusComponentOpens T j hj h).ι))
  · rw [boundaryComponentIdeal_of_not_isOpen T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def componentSupportMatches (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (orderLocusComponentSet T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((orderLocusComponentOpens T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      orderLocusComponentSet T j hj

theorem boundaryComponentIdeal_preimage_isOpen (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : componentSupportMatches T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (orderLocusComponentSet T j hj)
  · rw [boundaryComponentIdeal_of_isOpen T j hj h, hc h]
    exact h
  · rw [boundaryComponentIdeal_of_not_isOpen T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end BoundaryStepCompatibility

end SchemeGeometry

end
