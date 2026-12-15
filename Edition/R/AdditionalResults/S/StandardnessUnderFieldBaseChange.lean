/- Reading edition
Shows that base change of a standard resolution problem to a characteristic-zero field
extension is again standard.
-/

import Mathlib
import R.AdditionalResults.F.FieldBaseChangeOfNormalCrossings
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace ResolutionProblem

theorem base_change_isStandard (T : ResolutionProblem.{u}) (hV : T.Valid3) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.baseChange2 L f).Valid3 := by
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := hV.valid6
  have hFlat : AlgebraicGeometry.Flat (fieldSpecMap T.base L f) :=
    fieldSpecMapFlat T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      locallyOfFiniteType := ?_
      ideal_ne_zero := ?_
      one_le_mult := hV.one_le_mult
      valid6 := ?_
      smooth := ?_
      hChart8 := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.structureMap2 (fieldSpecMap T.base L f)))
  · exact hV.ideal_ne_zero.comap_of_flat2
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.structureMap2 (fieldSpecMap T.base L f)))
  · exact smooth_field_base_change T.structureMap2 (CommRingCat.ofHom f)
  · exact simple_normal_crossings_base_change T.structureMap2 (CommRingCat.ofHom f) T.boundary hV.hChart8

end ResolutionProblem

end SchemeGeometry
