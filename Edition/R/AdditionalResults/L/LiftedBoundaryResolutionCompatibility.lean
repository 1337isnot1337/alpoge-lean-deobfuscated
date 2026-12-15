/- Reading edition
Establishes stagewise compatibility for lifted boundary resolutions and shows that their
transformed ideals restrict to the original resolution ideals, including the unit
component case.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.R.ResidualFactorAfterMaxOrderFactorization
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
import R.AdditionalResults.B.BoundaryStageKernelAndInvariantSuccessor
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BlowupSequenceData

theorem MarkedAdmissible.approximable_of_good_approx {k : Type u} [Field k] {X : Scheme.{u}}
    {d : BlowupSequenceData X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.MarkedAdmissible p I m E) : d.MarkedAdmissible p I' m E' := by
  have hIc : ∀ t : ℕ, d.controlledIdeal I m t = d.controlledIdeal I' m t := fun t =>
    d.controlled_ideal_eq_of_comap_zero_eq I I' (by rw [d.proj_zero3]; exact hI) m t
  have hBoundaryListEq : ∀ t : ℕ, d.boundaryList2 E t = d.boundaryList2 E' t := fun t =>
    d.boundary_list_eq_of_comap_zero_eq E E' (by simp only [d.proj_zero3]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.factorization2 i hi
  · intro i hi
    rw [← hIc i]
    exact h.stepValid i hi
  · exact h.smooth_component_union_center
  · intro i hi
    rw [← hBoundaryListEq i]
    exact h.component_union_has_normal_crossings i hi

end BlowupSequenceData

namespace BoundaryStepCompatibility

theorem boundary_stage_invariant (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j] = T.boundary[j])
    (hTruncEq : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact boundaryStageInvariant_zero hres hno T j hj I₀ E₀ s hpr hSnc4 hIndexLt7 hGetEq hTruncEq
  | succ n ih =>
      exact BoundaryStageInvariant.succ3 (ih (Nat.le_of_succ_le ht)) hPowerBound22 hm hV hlift (Nat.lt_of_succ_le ht)

theorem lift_boundary_resolution_admissible (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j] = T.boundary[j])
    (hTruncEq : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).MarkedAdmissible T.structureMap2 I₀ T.mult E₀ := by
  have hlen : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (boundary_stage_invariant hres hno T j hj I₀ E₀ s hpr hPowerBound22 hm hV hlift hSnc4 hIndexLt7 hGetEq hTruncEq
      (i + 1) hi).exceptional_factor_of_invariant i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (boundary_stage_invariant hres hno T j hj I₀ E₀ s hpr hPowerBound22 hm hV hlift hSnc4 hIndexLt7 hGetEq hTruncEq
      i (le_of_lt hi)).center_support_subset_orderLocus2 hPowerBound22 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact lift_boundary_center_smooth hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (boundary_stage_invariant hres hno T j hj I₀ E₀ s hpr hPowerBound22 hm hV hlift hSnc4 hIndexLt7 hGetEq hTruncEq
      i (le_of_lt hi)).center_normalCrossings_boundary hlift hi

theorem lifted_ideal_comap_boundary_stage (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j] = T.boundary[j])
    (hTruncEq : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (boundary_stage_invariant hres hno T j hj I₀ E₀ s hpr hPowerBound22 hm hV hlift hSnc4 hIndexLt7 hGetEq hTruncEq
    t ht).controlledIdeal_comap_boundaryStage ht

private theorem identity_comap_ideal_eq (T : ResolutionProblem.{u}) :
    identityPullbackIdeal T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem lift_admissible_of_component_top
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) (hV : T.Valid3) [AlgebraicGeometry.IsNoetherian T.scheme]
    (hOrderLe8 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hTop17 : boundaryComponentIdeal T j hj = ⊤)
    (baseField2 : (boundaryProblemOfTop T j hj).Valid3)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.locallyOfFiniteType
  have := hV.smooth
  have hBoundaryEq : identityPullbackBoundary T = T.boundary := identity_pullback_boundary_eq T
  have hIdealEq : identityPullbackIdeal T = T.ideal := identity_comap_ideal_eq T
  have hIndexLt7 : j < (identityPullbackBoundary T).length := by rw [hBoundaryEq]; exact hj
  have hSnc4 : IsSimpleNormalCrossings T.structureMap2 (identityPullbackBoundary T) := by rw [hBoundaryEq]; exact hV.hChart8
  have hBoundaryGetElem : ∀ h : j < (identityPullbackBoundary T).length,
      (identityPullbackBoundary T)[j]'h = T.boundary[j] := by
    rw [hBoundaryEq]
    intro _
    rfl
  have hLengthBound3 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have hTruncEq : List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j)
      = (identityPullbackBoundary T).eraseIdx j := by
    rw [hBoundaryEq, ← hLengthBound3, List.take_length]
  have hMultBound : IteratedIdealPowerBound T.base T.structureMap2 (identityPullbackIdeal T) T.mult := by
    rw [hIdealEq]; exact hPowerBound22
  have main := lift_boundary_resolution_admissible hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr
    hMultBound hV.one_le_mult baseField2 hlift hSnc4 hIndexLt7 (hBoundaryGetElem hIndexLt7) hTruncEq
  exact BlowupSequenceData.MarkedAdmissible.approximable_of_good_approx (by simp only [hIdealEq]) (by simp only [hBoundaryEq]) main

theorem lifted_ideal_comap_of_component_top
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) (hV : T.Valid3) [AlgebraicGeometry.IsNoetherian T.scheme]
    (hOrderLe8 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hPowerBound22 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hTop17 : boundaryComponentIdeal T j hj = ⊤)
    (baseField2 : (boundaryProblemOfTop T j hj).Valid3)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) (ht : t ≤ s.length) :
    ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
        T.ideal T.mult t).comap
      (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.locallyOfFiniteType
  have := hV.smooth
  have hBoundaryEq : identityPullbackBoundary T = T.boundary := identity_pullback_boundary_eq T
  have hIdealEq : identityPullbackIdeal T = T.ideal := identity_comap_ideal_eq T
  have hIndexLt7 : j < (identityPullbackBoundary T).length := by rw [hBoundaryEq]; exact hj
  have hSnc4 : IsSimpleNormalCrossings T.structureMap2 (identityPullbackBoundary T) := by rw [hBoundaryEq]; exact hV.hChart8
  have hBoundaryGetElem : ∀ h : j < (identityPullbackBoundary T).length,
      (identityPullbackBoundary T)[j]'h = T.boundary[j] := by
    rw [hBoundaryEq]
    intro _
    rfl
  have hLengthBound3 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have hTruncEq : List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j)
      = (identityPullbackBoundary T).eraseIdx j := by
    rw [hBoundaryEq, ← hLengthBound3, List.take_length]
  have hMultBound : IteratedIdealPowerBound T.base T.structureMap2 (identityPullbackIdeal T) T.mult := by
    rw [hIdealEq]; exact hPowerBound22
  have main := lifted_ideal_comap_boundary_stage hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr
    hMultBound hV.one_le_mult baseField2 hlift hSnc4 hIndexLt7 (hBoundaryGetElem hIndexLt7) hTruncEq t ht
  have hc := BlowupSequenceData.controlled_ideal_eq_of_comap_zero_eq
    (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr)
    (identityPullbackIdeal T) T.ideal (by simp only [hIdealEq]) T.mult t
  rw [← hc]
  exact main

end BoundaryStepCompatibility

end SchemeGeometry

end
