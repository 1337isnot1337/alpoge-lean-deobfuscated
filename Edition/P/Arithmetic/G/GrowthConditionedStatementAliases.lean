/- Reading edition
Defines three propositions stating that the growth properties imply, respectively, an
infinite place chart statement, an auxiliary statement, and the indexed β logarithm sum
lower bound.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

def InfinitePlaceChartBoundFromGrowth : Prop := GrowthIterationProperties → InfinitePlaceChartBound

def DiagonalLogSumBoundFromGrowth : Prop := GrowthIterationProperties → DiagonalLogSumLowerBound

def IndexedBetaLogSumBoundFromGrowth : Prop := GrowthIterationProperties → IndexedBetaLogSumLowerBound

end ArithmeticCore.FixedDegree2
