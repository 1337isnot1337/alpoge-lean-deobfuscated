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
    (hPolyValueStep : PolynomialValueStep) (hAdmissibleLength : CoeffNatAbsSumProperties) (hDerivBoundStep : DerivPolynomialBoundStep)
    (hMatrixInvariant2 : DerivPolynomialMatrixInvariant) (hAux35 : GaloisFixedImpliesMem) (hValueInField : DerivValueInFieldStep)
    (hLogHeightBudget : LogHeightBudgetInequality) (hMain21 : LowerBoundAssemblyStep) : DerivativeBoundFromPolynomialValues :=
  fun hSizeG hReductionEst => hMain21 hSizeG hReductionEst (hPolyValueStep hBase37 (hStep44 hBase37)) (hDerivBoundStep hAdmissibleLength)
    (hValueInField hAux35 hMatrixInvariant2) hLogHeightBudget

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
