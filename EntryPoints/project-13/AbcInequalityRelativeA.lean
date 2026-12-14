import Statements.AbcInequalityRelative
import P.M23062

/-!
The relative form is the fixed-degree statement. Transport its proof along the definitional equality.

Source · project-13 · Statements.AbcInequalityRelativeProvedA · lines 1–19
-/

namespace ReadingEdition.AbcInequalityRelativeAAdapter

open w439130.w078010 renaming
  w343941 → fixedDegreeProof,
  w968224 → sourceAbcRelativeFixedDegree
open w351061 renaming
  ht → sourceAbsoluteLogHeight,
  w647290 → sourceLogarithmicRadical
open w439130.v274497 renaming
  w412950 → sourceRelativeAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourceLogarithmicRadical_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @sourceLogarithmicRadical := rfl
theorem sourceRelativeAt_eq : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @sourceRelativeAt := rfl
theorem sourceAbcRelativeFixedDegree_eq : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @sourceAbcRelativeFixedDegree := rfl

theorem target_eq : AbcInequalityRelative.RelativeForm = (sourceAbcRelativeFixedDegree) := rfl

theorem relativeAbc : AbcInequalityRelative.RelativeForm := Eq.mpr target_eq fixedDegreeProof

end ReadingEdition.AbcInequalityRelativeAAdapter
