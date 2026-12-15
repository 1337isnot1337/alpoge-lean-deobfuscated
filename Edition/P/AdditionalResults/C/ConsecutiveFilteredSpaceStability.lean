/- Reading edition
Uses a uniform denominator to obtain consecutive degrees satisfying the stability
conditions and the multiplication identity for recursive submodules.
-/

import P.AdditionalResults.J.JacobianValuationsAndUniformDenominators
import P.AdditionalResults.G.GradedSubmoduleStabilization
set_option autoImplicit false

namespace DerivationHeights.Frame2
theorem fin : TaggedSpanBound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S h => h.den.elim fun e ⟨Δ, m, z, b⟩ => CoordPolynomial.exists_full_succ_of_denominator S h e Δ m z b
end DerivationHeights.Frame2
