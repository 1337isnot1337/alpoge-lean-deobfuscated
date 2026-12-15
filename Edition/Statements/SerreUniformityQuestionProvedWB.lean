/- Reading edition
The proof identifies the public strong uniformity assertion with the imported theorem type
and transports its proof. For primes above the stated degree-dependent bound, the
assertion realizes every determinant-one matrix on the elliptic curve’s p-torsion and
every invertible matrix when the prime is unramified.
-/

import Statements.SerreUniformityQuestion
import P.Arithmetic.U.UniformityFromHeightEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem StrongSerreUniformityProof.definitions_eq : @SerreUniformityQuestion.StrongUniformity = @_root_.largePrimeTorsionGaloisImage := rfl

theorem StrongSerreUniformityProof.target_matches : SerreUniformityQuestion.StrongUniformity = (type_of% @strong_uniformity) :=
  StrongSerreUniformityProof.definitions_eq

theorem StrongSerreUniformityProof.published_result : SerreUniformityQuestion.StrongUniformity := StrongSerreUniformityProof.target_matches.mpr @strong_uniformity
