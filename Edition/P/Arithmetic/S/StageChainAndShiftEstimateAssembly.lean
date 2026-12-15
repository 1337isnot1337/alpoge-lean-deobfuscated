/- Reading edition
Combines chain filtrations, weight and degree estimates, rescaling monotonicity,
coefficient bounds and shift estimates to establish the stage chain filtration principle.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

namespace ArithmeticCore.FixedDegree2

theorem assemble_chain_and_shift_estimates (chain : StageCriterionFromGenerators) (mono : WeightBoundRelaxation) (ev_constant_lift : IdentitySegmentEqualsShift)
    (change : SegmentBlockMatrixTransfer) (weight : WeightBoundOfSlotDegreeSum) (degree : UnitWeightSlotDegreeFormula) (torusElement : RescalingFormulaBoundMono)
    (segment_coefficient_filtration_bound : SegmentCoefficientFiltrationBound) (hWeightTransfer : FilteredSpanReindexMono) (top : TerminalStageBoundReduction) (auxiliary : LocalStageCoefficientBound)
    (sectionMassDefect : ChartTailBoundReduction) (auxiliary_structure_of_components : StageBetaBoundReduction) (inverse : StageInverseReduction) (sectionFamily_exists : StageTailBoundReduction)
    (shift : ActiveKeyBoundReduction) (step : RowInterpolationReduction) (false_of_approximation_and_cells : GlobalStageEstimate) (diagonalIteratedJump : StageSequenceBound) :
    StageChainFiltrationAssembly := by
  intro span linear Lemmas2 normal chart2 triangular_leading_coeff_formula G hG
  have inv := inverse span
  exact diagonalIteratedJump chain span weight segment_coefficient_filtration_bound hWeightTransfer degree
    (step span Lemmas2 weight (top span normal mono weight hWeightTransfer)
      (auxiliary_structure_of_components span linear Lemmas2 triangular_leading_coeff_formula weight (auxiliary span chart2 torusElement weight)
        (sectionMassDefect span linear change))
      (sectionFamily_exists span linear change inv))
    (shift span linear ev_constant_lift weight inv) G (false_of_approximation_and_cells span degree G hG)

end ArithmeticCore.FixedDegree2
