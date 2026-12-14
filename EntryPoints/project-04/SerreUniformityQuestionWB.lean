import Statements.SerreUniformityQuestion
import P.M83833

/-!
The proof identifies the public strong uniformity assertion with the imported theorem
type and transports its proof. For primes above the stated degree-dependent bound, the
assertion realizes every determinant-one matrix on the elliptic curve’s p-torsion and
every invertible matrix when the prime is unramified.

Source · project-04 · Statements.SerreUniformityQuestionProvedWB · lines 1–13
-/

namespace ReadingEdition.SerreUniformityQuestionWBAdapter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- Check that the public and imported strong uniformity propositions are definitionally
-- equal.
theorem StrongSerreUniformityProof.strongUniformityDefinitionsAgree : @SerreUniformityQuestion.StrongUniformity = @_root_.w882379 := rfl

-- Express this equality using the actual type of the imported proof.
theorem StrongSerreUniformityProof.strongUniformityEqImportedTheoremType : SerreUniformityQuestion.StrongUniformity = (type_of% @w849015) :=
  StrongSerreUniformityProof.strongUniformityDefinitionsAgree

-- Transport the imported proof back to the public strong uniformity proposition.
theorem StrongSerreUniformityProof.proveStrongSerreUniformity : SerreUniformityQuestion.StrongUniformity := StrongSerreUniformityProof.strongUniformityEqImportedTheoremType.mpr @w849015

end ReadingEdition.SerreUniformityQuestionWBAdapter
