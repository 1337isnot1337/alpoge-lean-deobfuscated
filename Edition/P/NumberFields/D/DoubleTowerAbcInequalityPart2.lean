/- Reading edition
Defines a number field height bound in terms of the logarithmic radical, normalized log
discriminant and field degree with an explicit double tower coefficient.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2

namespace ArithmeticCore.NumberFields.Bounded2
open NumberField Module StatementData

def InequalityFixedDegree2 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical2 x + (expTower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end ArithmeticCore.NumberFields.Bounded2
