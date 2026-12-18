/- Reading edition
Defines the collection of arithmetic lattice estimates, specializes a filtration estimate
to reductions, and derives the collection from its component inequalities.
-/

import P.Arithmetic.A.AdmissibleRegionFromRecovery

section

noncomputable section

namespace ArithmeticCore.E.Preliminaries

def arithmeticLatticeEstimates : Prop :=
  WeightedShiftedRelationBounds ∧ WeightedShiftedRelationTriangle ∧ degreeAndJoinDefectBounds ∧ GeneratedEvalDegreeBound ∧ extendLie ∧ PrimeSubsetSelection ∧ ExpressionDefectExceptionalPrimesBound ∧ ReductionSupInfDistBound ∧ ReductionEvalDistBound ∧ admissibleRegion ∧ UnipotentCriterion ∧ totalVGram ∧ HasBoundedEqualityExpansion ∧ reducedFiltrationStepEstimate

theorem reduced_filtration_step_estimate : reducedStepFromStepEstimate := fun h A P y w v e r b hB hr hl hd =>
    h _ (A.reduceFiltration P y) w v e r b hB hr hl hd

theorem assemble_arithmetic_lattice_estimates (e1 : WeightedShiftedRelationBounds) (e2 : WeightedShiftedRelationTriangle) (one_le_I_two : degreeAndJoinDefectBounds) (hEvalDegree2 : evalDegreeFromPairBounds) (mk : extendLie) (hPrimeSelection : PrimeSubsetSelection) (hCertificate8 : conjugationReduction)
    (r1 : ReductionSupInfDistBound)
    (r2 : evalReductionFromSupInf) (hUnipotent : UnipotentCriterion) (hTotalGram : totalVGram) (hStepEstimate6 : stepEstimateFromGaussianTailBounds) : arithmeticLatticeEstimates :=
  have w := hEvalDegree2 one_le_I_two
  have n := hStepEstimate6 hUnipotent hTotalGram
  have m := hCertificate8 mk one_le_I_two w
  have r := r2 r1
  ⟨e1, e2, one_le_I_two, w, mk, hPrimeSelection, m, r1, r, reduction_estimate_of_defect_bound r m, hUnipotent, hTotalGram, n, reduced_filtration_step_estimate n⟩

end ArithmeticCore.E.Preliminaries
