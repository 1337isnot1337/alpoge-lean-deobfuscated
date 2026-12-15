/- Reading edition
The binary polynomial is evaluated at integer pairs. Its values can be rational. The proof
applies the imported sparsity bound.
-/

import Statements.PolynomialValues
import P.Arithmetic.S.ShafarevichPairingConsequences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValues3

theorem source_eq2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.ev := rfl
theorem evaluation_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.val := rfl
theorem statement_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceLandauFew := rfl
theorem statement_eq_root : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceFewIfBelow := rfl

theorem target_matches : PolynomialValues.FewValues = (_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceFewIfBelow) := rfl

theorem published_result : PolynomialValues.FewValues := Eq.mpr target_matches _root_.ArithmeticCore.Deduction2.BinaryValues2.fewValuesProof

end PolynomialValues3
