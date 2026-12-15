/- Reading edition
Specializes the binary form radical bound parameter using the root auxiliary offset,
certificate depth, and parameter elimination bound for the given degree.
-/

import P.NumberFields.W.WittGraphRadicalBoundParameters
import P.Arithmetic.E.ExplicitWittEliminationParameters

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

def explicitRadicalBoundParameter (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  radicalBoundParameter B (rootAuxiliaryOffset q) (certificateDepth q) (parameterEliminationBound2 q) q n

end ArithmeticCore.NumberFields.CoordDual
