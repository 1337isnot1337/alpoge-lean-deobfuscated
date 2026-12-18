/- Reading edition
Records that the reduction of a scheme's defining ideal modulo a valuation subring of the
algebraic numbers is definitionally the reduced ideal of that defining ideal.
-/

import Mathlib
import P.AdditionalResults.O.OrbitZeroSetProofSkeleton
import P.AdditionalResults.R.ReductionModuloPrimesOverQBar
import P.AdditionalResults.S.SpecializationOfPointsUnderReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground
noncomputable section

theorem schemeReduction_eq_reducedIdeal (S : Scheme2 Qbar) (V : ValuationSubring Qbar) : reducedDefiningIdeal S V = reducedIdeal V S.I := rfl

end
end BoundContext
