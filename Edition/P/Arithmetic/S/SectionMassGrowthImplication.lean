/- Reading edition
Defines the proposition that the stated properties of iterated growth functions imply the
section mass inequality for admissible stages.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

def SectionMassInequalityFromGrowth : Prop := GrowthIterationProperties → SectionMassInequality

end ArithmeticCore.FixedDegree2
