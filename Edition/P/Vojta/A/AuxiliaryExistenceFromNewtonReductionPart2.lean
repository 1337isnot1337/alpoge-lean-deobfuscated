/- Reading edition
Combines chart vanishing, homogenization bounds, nonvanishing and weighted ideal
representations to derive auxiliary existence from counting and bounded Witt Jacobian
inversion.
-/

module
public import P.Vojta.A.AuxiliaryChartPolynomialSiegelPart2
public import P.Vojta.C.ChartTransformWeightBoundPart2
public import P.Vojta.C.ChartTransformNonvanishingPart2
public import P.Vojta.C.ChartVanishingToIdealMembershipPart2
public import P.Vojta.W.WittChartRescalingByClearingPowersPart3
public import P.Vojta.C.ChartVanishingAssemblyPart2

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem newton_reduction_of_chart_inputs : NewtonReduction :=
  auxiliary_counting_reduction positive_char_specialization positive_char_polynomial_statement witt_reduction_statement
    witt_specialization_statement_holds witt_specialization_estimate

end ArithmeticCore.V.FourPointHypotheses
