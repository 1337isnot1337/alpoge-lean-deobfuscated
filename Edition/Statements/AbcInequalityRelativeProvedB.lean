/- Reading edition
The all-degrees statement combines two explicit slope bounds. The order of the conjunction
matters.
-/

import Statements.AbcInequalityRelative
import P.Arithmetic.F.FlatSlopeOneFixedDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AdjoinData

theorem source_eq2 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem evaluation_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.StatementData.logarithmicRadical2 := rfl
theorem statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.ArithmeticCore.Flat.sourceAllFieldsAt := rfl
theorem statement_eq_root : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.ArithmeticCore.Flat.sourceSlopeTwoWith := rfl
theorem source_type_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.ArithmeticCore.Flat.sourceSlopeOneWith := rfl
theorem source_term_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.ArithmeticCore.Flat.sourceSlopeTwoExplicit := rfl
theorem source_curve_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.ArithmeticCore.Flat.sourceSlopeOneExplicit := rfl

theorem target_matches : AbcInequalityRelative.AllDegrees = (_root_.ArithmeticCore.Flat.sourceSlopeTwoExplicit ∧ _root_.ArithmeticCore.Flat.sourceSlopeOneExplicit) := rfl

theorem published_result : AbcInequalityRelative.AllDegrees := Eq.mpr target_matches (⟨_root_.ArithmeticCore.Flat.slopeTwoProof, _root_.ArithmeticCore.Flat.slopeOneProof⟩ : _root_.ArithmeticCore.Flat.sourceSlopeTwoExplicit ∧ _root_.ArithmeticCore.Flat.sourceSlopeOneExplicit)

end AdjoinData
