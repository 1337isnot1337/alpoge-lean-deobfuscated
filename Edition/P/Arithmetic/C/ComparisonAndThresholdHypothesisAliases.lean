/- Reading edition
Introduces abbreviations for an imported comparison hypothesis and the computability
requirements on the auxiliary constant and vanishing threshold.
-/

import P.Arithmetic.C.ConditionalEffectiveAbcConstruction
import P.Arithmetic.U.UniformComparisonBoundCriteria

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore.E

abbrev comparisonHypothesis : Prop := UniformDimensionBounds.diagonalComparisonBoundComputable
abbrev thresholdComputability : Prop := vanishingThresholdComputability

end ArithmeticCore.E.AdmissibleBounds
