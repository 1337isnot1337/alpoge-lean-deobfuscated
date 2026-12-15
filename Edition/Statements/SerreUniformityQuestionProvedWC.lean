/- Reading edition
The public assertion that the Galois action on p-torsion realises every invertible matrix
for sufficiently large unramified primes under the stated non-CM hypothesis agrees
definitionally with the imported proposition. The proof transfers the imported theorem
across this equality.
-/

import Statements.SerreUniformityQuestion
import P.AdditionalResults.N.NumberFieldSerreUniformityResult

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityProof.definitions_eq : @SerreUniformityQuestion.SerreUniformity = @_root_.numberFieldSerreUniformity := rfl

theorem SerreUniformityProof.target_matches : SerreUniformityQuestion.SerreUniformity = (type_of% @number_field_serre_uniformity) :=
  SerreUniformityProof.definitions_eq

theorem SerreUniformityProof.published_result : SerreUniformityQuestion.SerreUniformity := SerreUniformityProof.target_matches.mpr @number_field_serre_uniformity
