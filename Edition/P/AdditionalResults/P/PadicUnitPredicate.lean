/- Reading edition
Defines the property that an element has absolute value one under every ring embedding
into the algebraic closure of the p-adic numbers.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.I.IntegralPadicNormExponentCondition
import Mathlib

namespace AbelianVarietyArithmetic

open Height
section PadicEmbeddings
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def IsPadicUnit (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end PadicEmbeddings

end AbelianVarietyArithmetic
