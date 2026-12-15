/- Reading edition
Combines chart vanishing, homogenization bounds, nonvanishing and weighted ideal
representations to derive auxiliary existence from counting and bounded Witt Jacobian
inversion.
-/

module
public import P.Vojta.A.AuxiliaryChartPolynomialSiegel
public import P.Vojta.C.ChartTransformWeightBound
public import P.Vojta.C.ChartTransformNonvanishing
public import P.Vojta.C.ChartVanishingToIdealMembership
public import P.Vojta.W.WittChartRescalingByClearingPowersPart2
public import P.Vojta.C.ChartVanishingAssembly

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem newton_reduction_of_chart_inputs : NewtonReduction :=
  auxiliary_counting_reduction positive_char_specialization positive_char_polynomial_statement witt_reduction_statement
    witt_specialization_statement_holds witt_specialization_estimate

end ArithmeticCore.V.FourPointHypotheses
