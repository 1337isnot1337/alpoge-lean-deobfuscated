/- Reading edition
Instantiates the combined Newton reduction with its five concrete proved inputs, including
the slot degree bound and the transform nonvanishing result.
-/

import P.ExplicitBounds.W.WeightedChartAuxiliaryPolynomial
import P.ExplicitBounds.T.TransformedPolynomialSlotDegree
import P.ExplicitBounds.T.TransformPreservesNonvanishing
import P.ExplicitBounds.C.ChartVanishingToWeightedIdeal
import P.ExplicitBounds.W.WeightedWittChartDenominatorClearing
import P.ExplicitBounds.N.NewtonReductionCombination

section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

theorem newton_reduction_assembled : auxiliaryExistenceFromCounting :=
  newton_reduction_combination exists_chart_vanishing_polynomial slot_degree_bound_holds transform_ne_zero
    weighted_ideal_of_chart_vanishing weighted_chart_representation

end ArithBounds.ProjectiveEstimates.OrderedLevels
