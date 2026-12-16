/- Reading edition
Defines the abc height inequality for x ≠ 0, 1 over a number field F. A triple exponential
sets the coefficient and a double exponential gives the power of 1 + log [F : ℚ].
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2

namespace ArithmeticCore.NumberFields.Bounded2
open NumberField Module StatementData

def TripleTowerAbcInequality : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical2 x + (expTower 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ expTower 2 (2 ^ 11 * (t + 2)))

end ArithmeticCore.NumberFields.Bounded2
