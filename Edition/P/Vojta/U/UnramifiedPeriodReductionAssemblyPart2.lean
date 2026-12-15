/- Reading edition
Combines root derivative power sums, cleared representations, weighted root traces, and
auxiliary chart representation and lifting to establish the unramified reduction.
-/

module
public import P.Vojta.P.PeriodRepresentationDenominatorClearingPart2
public import P.Vojta.C.ClearingTeichmullerInverseWeightsPart2
public import P.Vojta.S.ScaledReciprocalRootHasseExpansionsPart2
public import P.Vojta.B.BoundedAuxiliaryChartRepresentationsPart2
public import P.Vojta.T.TrivialChartGenericPointDescentPart2
public import P.Vojta.A.AuxiliaryChartArithmeticLiftingPart2
public import P.Vojta.R.RootPowerFiltrationAndSummationPart2
public import P.Vojta.S.SimpleWittRootWeightBoundsPart2
public import P.Vojta.E.EvaluatedWittFiltrationLawsPart2
public import P.Vojta.W.WeightedWittRootTraceReductionPart2
public import P.Vojta.R.RootDerivativePowerSumPolynomialsPart2
public import P.Vojta.D.DistinctResidueWittPolynomialSplittingPart2

@[expose] public section

namespace ArithmeticCore.V.PeriodRepresentation

theorem period_representation_bounds : MainTheorem :=
  unramified_reduction_of_components exists_root_derivative_power_sum exists_cleared_representation
    (auxiliary_chart_representation weighted_span_laws (weighted_root_trace_reduction weighted_span_laws simple_root_weight clearInverseWeight_holds root_sum_mem_evaluatedFiltration) periodRepresentation_holds witt_splitting_of_separable_reduction coord_dual_of_trivial_polynomial)
    auxiliary_chart_lifting

end ArithmeticCore.V.PeriodRepresentation
