/- Reading edition
The relative form is the fixed-degree statement. Transport its proof along the
definitional equality.
-/

import Statements.AbcInequalityRelative
import P.Arithmetic.F.FixedDegreeAbcProofAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticDeductions

theorem relative_form_log_height_eq : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem relative_form_log_radical_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.StatementData.logarithmicRadical2 := rfl
theorem relative_at_eq : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @_root_.ArithmeticCore.UniformExplicitBoundsForm.sourceRelativeAt := rfl
theorem fixed_degree_relative_abc_eq : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @_root_.ArithmeticCore.FixedDegree2.sourceAbcRelativeFixedDegree := rfl

theorem target_matches : AbcInequalityRelative.RelativeForm = (_root_.ArithmeticCore.FixedDegree2.sourceAbcRelativeFixedDegree) := rfl

theorem published_result : AbcInequalityRelative.RelativeForm := Eq.mpr target_matches _root_.ArithmeticCore.FixedDegree2.fixedDegreeProof

end ArithmeticDeductions
