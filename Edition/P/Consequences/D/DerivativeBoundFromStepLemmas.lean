/- Reading edition
Combines all proved step propositions, from lattice avoidance through Leibniz formula,
size bounds, field membership and height budget, to derive the derivative bound from
polynomial values.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

theorem derivative_bound_from_steps (hBase37 : ShiftedTorsionNotInLattice) (hStep44 : DirectionalDerivFormulaStep)
    (hESpec3 : PolynomialValueStep) (hEstimates : CoeffNatAbsSumProperties) (hSize2 : DerivPolynomialBoundStep)
    (hAddStep : DerivPolynomialMatrixInvariant) (hAux35 : GaloisFixedImpliesMem) (hGammaExists : DerivValueInFieldStep)
    (hSumMul : LogHeightBudgetInequality) (hMain21 : LowerBoundAssemblyStep) : DerivativeBoundFromPolynomialValues :=
  fun hSizeG hReductionEstimates => hMain21 hSizeG hReductionEstimates (hESpec3 hBase37 (hStep44 hBase37)) (hSize2 hEstimates)
    (hGammaExists hAux35 hAddStep) hSumMul

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
