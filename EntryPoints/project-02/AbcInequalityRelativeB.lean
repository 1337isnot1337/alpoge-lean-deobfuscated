import Statements.AbcInequalityRelative
import P.M25374

/-!
The all-degrees statement combines two explicit slope bounds. The order of the conjunction matters.

Source · project-02 · Statements.AbcInequalityRelativeProvedB · lines 1–22
-/

namespace ReadingEdition.AbcInequalityRelativeBAdapter

open w439130.Flat renaming
  w371920 → slopeTwoProof,
  w166037 → slopeOneProof,
  w297938 → sourceAllFieldsAt,
  w780692 → sourceSlopeTwoWith,
  w915987 → sourceSlopeOneWith,
  w377971 → sourceSlopeTwoExplicit,
  w702975 → sourceSlopeOneExplicit
open w351061 renaming
  ht → sourceAbsoluteLogHeight,
  w647290 → sourceLogarithmicRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourceLogarithmicRadical_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @sourceLogarithmicRadical := rfl
theorem sourceAllFieldsAt_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @sourceAllFieldsAt := rfl
theorem sourceSlopeTwoWith_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @sourceSlopeTwoWith := rfl
theorem sourceSlopeOneWith_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @sourceSlopeOneWith := rfl
theorem sourceSlopeTwoExplicit_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @sourceSlopeTwoExplicit := rfl
theorem sourceSlopeOneExplicit_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @sourceSlopeOneExplicit := rfl

theorem target_eq : AbcInequalityRelative.AllDegrees = (sourceSlopeTwoExplicit ∧ sourceSlopeOneExplicit) := rfl

theorem allDegreesAbc : AbcInequalityRelative.AllDegrees := Eq.mpr target_eq (⟨slopeTwoProof, slopeOneProof⟩ : sourceSlopeTwoExplicit ∧ sourceSlopeOneExplicit)

end ReadingEdition.AbcInequalityRelativeBAdapter
