/- Reading edition
For a base change square along a smooth map, the left map is smooth, structure maps
commute, field base change stays standard, order bounds pull back, and flat base change
compatibility holds.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FlatBaseChangeCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.O.OrderPreservationUnderPullback
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BoundaryCenterAlgorithmReindexedPullback
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BaseChangeSquare

variable {T : ResolutionProblem.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem smooth_left (S : BaseChangeSquare T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem left_comp_structure_eq (S : BaseChangeSquare T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.structureMap2 = q) :
    S.left ≫ S.structureMap2 = S.top ≫ q := by
  rw [← S.proj_comp, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem cover_problem_base_change_standard (hBasic : BoundaryIntersectionHypotheses.{u}) (S : BaseChangeSquare T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.targetModel.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.targetProblem k' q E).Valid3) :
    (S.problem2.pullbackOverField S.targetModel k' (S.top ≫ q) S.left).Valid3 :=
  hBasic.boundaryChange (S.targetProblem k' q E) hV
    ((S.problem2.pullbackOverField S.targetModel k' (S.top ≫ q) S.left).boundary) hE.symm

theorem order_comap_left_le_mult (S : BaseChangeSquare T g) (hT : T.Valid3)
    (hg : PreservesOrderAfterPullback T g)
    (hSplit23 : ∀ x : ↥S.sourceModel, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.targetModel) :
    orderAt (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.orderAt_comap_left_le hT hg S.ideal _ hSplit23 y

end BaseChangeSquare

theorem flat_base_change_compat (hG : ResolutionBlowupHypotheses.{u}) (τ : IsoTransportAxioms.{u}) (n : ℕ)
    (F hFilter4 : ResolutionAlgorithm.{u}) (hF : BoundedOrderTowerCompatibility (fun d => d ≤ n) F hFilter4)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.structureMap2 = q) :
    FlatBaseChangeCompat τ F n T g T.base q := by
  have hMapValid : PreservesOrderAfterPullback T g := preserves_order_pullback_of_smooth T hT g
  refine ⟨?_, ?_, ?_, ?_, hMapValid⟩
  · intro S hSplit23 E hE hV hBoundaryHyp
    have : AlgebraicGeometry.Smooth S.left := BaseChangeSquare.smooth_left S
    exact hF.smoothPullback S.problem2 S.valid (le_trans S.dim_le hdim) hSplit23 S.targetModel
      (S.top ≫ q) S.left (BaseChangeSquare.left_comp_structure_eq S q hq) E hE hV hBoundaryHyp
      (fun y => BaseChangeSquare.order_comap_left_le_mult S hT hMapValid hSplit23 y)
  · exact inferInstance
  · intro S hValEq2 E hE hVCond
    have : AlgebraicGeometry.Smooth S.left := BaseChangeSquare.smooth_left S
    exact boundary_algorithm_smooth_pullback hG.monomialData τ S.problem2 hValEq2
      S.targetModel (S.top ≫ q) S.left (BaseChangeSquare.left_comp_structure_eq S q hq) E hE hVCond
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := BaseChangeSquare.smooth_left S
    exact hG.residual_part_smooth_pullback_equiv S.problem2 S.valid S.targetModel
      (S.top ≫ q) S.left (BaseChangeSquare.left_comp_structure_eq S q hq)
      (BaseChangeSquare.cover_problem_base_change_standard hG.monomialData S T.base q E hE hV)
      E hE hV

end SchemeGeometry

end
