/- Reading edition
Shows that pulling a standard resolution problem back along a smooth morphism with
quasi-compact structure map gives a standard problem.
-/

import Mathlib
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace ResolutionProblem

theorem pullback_isStandard_of_smooth (T : ResolutionProblem.{u}) (hV : T.Valid3) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.structureMap2 = q) :
    (T.pullbackAlong Y q h).Valid3 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.structureMap2) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structureMap2)
    infer_instance
  · exact hV.ideal_ne_zero.comap_of_flat2 h
  · show AlgebraicGeometry.Smooth (h ≫ T.structureMap2)
    infer_instance
  · exact snc_of_smooth_pullback T.structureMap2 h T.boundary hV.hChart8

end ResolutionProblem

end SchemeGeometry
