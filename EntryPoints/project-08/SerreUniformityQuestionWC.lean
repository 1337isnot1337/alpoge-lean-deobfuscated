import Statements.SerreUniformityQuestion
import P.AdditionalResults.N.NumberFieldSerreUniformityResult

/-!
The public assertion that the Galois action on p-torsion realises every invertible
matrix for sufficiently large unramified primes under the stated non-CM hypothesis
agrees definitionally with the imported proposition. The proof transfers the imported
theorem across this equality.

Source · project-08 · Statements.SerreUniformityQuestionProvedWC · lines 1–13
-/

namespace ReadingEdition.SerreUniformityQuestionWCAdapter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- Definitional equality identifies the explicit prime bound, the discriminant
-- restriction and the full Galois image conclusion.
theorem SerreUniformityProof.serreUniformityDefinition_eq : @SerreUniformityQuestion.SerreUniformity = @_root_.numberFieldSerreUniformity := rfl

-- Restating the equality using the imported theorem's type makes it directly applicable
-- to that proof.
theorem SerreUniformityProof.serreUniformity_eq_importedType : SerreUniformityQuestion.SerreUniformity = (type_of% @number_field_serre_uniformity) :=
  SerreUniformityProof.serreUniformityDefinition_eq

-- Transport the imported proof to the public uniformity proposition.
theorem SerreUniformityProof.serreUniformityOverNumberFields : SerreUniformityQuestion.SerreUniformity := SerreUniformityProof.serreUniformity_eq_importedType.mpr @number_field_serre_uniformity

end ReadingEdition.SerreUniformityQuestionWCAdapter
