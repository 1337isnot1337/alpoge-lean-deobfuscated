import Statements.AbcInequalityRelative
import P.Arithmetic.F.FlatSlopeOneFixedDegree

/-!
The all-degrees statement combines two explicit slope bounds. The order of the conjunction matters.

Source · project-02 · Statements.AbcInequalityRelativeProvedB · lines 1–22
-/

namespace ReadingEdition.AbcInequalityRelativeBAdapter

open ArithmeticCore.Flat (slopeTwoProof slopeOneProof sourceAllFieldsAt sourceSlopeTwoWith sourceSlopeOneWith)
open ArithmeticCore.Flat (sourceSlopeTwoExplicit sourceSlopeOneExplicit)
open StatementData renaming
  ht → sourceAbsoluteLogHeight,
  logarithmicRadical2 → sourceLogarithmicRadical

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
