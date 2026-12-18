import Statements.PolynomialValues
import P.Arithmetic.S.ShafarevichPairingConsequences

/-!
The binary polynomial is evaluated at integer pairs. Its values can be rational. The proof applies the imported sparsity bound.

Source · project-07 · Statements.PolynomialValuesProvedA · lines 1–19
-/

namespace ReadingEdition.PolynomialValuesAAdapter

open ArithmeticCore.Deduction2.BinaryValues2 (fewValuesProof sourceLandauFew LandauFewOfBddBelow)
open ArithmeticCore.Deduction2.BinaryValues2 renaming
  ev → sourceEvaluation,
  val → sourceIntegerEvaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceEvaluation_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @sourceEvaluation := rfl
theorem sourceIntegerEvaluation_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @sourceIntegerEvaluation := rfl
theorem sourceLandauFew_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @sourceLandauFew := rfl
theorem landau_few_of_bdd_below_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @LandauFewOfBddBelow := rfl

theorem target_eq : PolynomialValues.FewValues = (LandauFewOfBddBelow) := rfl

theorem fewPolynomialValues : PolynomialValues.FewValues := Eq.mpr target_eq fewValuesProof

end ReadingEdition.PolynomialValuesAAdapter
