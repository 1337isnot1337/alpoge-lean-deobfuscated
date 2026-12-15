/- Reading edition
Specializes the explicit relative height inequality to extensions of ℚ and simplifies the
rational discriminant to obtain the sharp inequality in every degree.
-/

import P.AdditionalResults.T.TripleExponentialSharpInequalityPart2
import P.Arithmetic.R.RelativeRadicalHeightInequality

namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField

theorem deriveSharpAllDegrees (h : ExplicitRelativeHeightInequality) : StatementData.SharpInequalityAllDegrees2 :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, StatementData.expTower] using this

end ArithmeticCore.UniformExplicitBoundsForm
