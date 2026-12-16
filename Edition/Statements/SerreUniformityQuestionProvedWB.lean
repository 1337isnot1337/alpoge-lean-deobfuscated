/- Reading edition
Assume that the elliptic curve over a number field has no complex
multiplication. Above the degree-dependent bound on the prime p, the Galois
image on p-torsion contains SL₂. If p does not divide the field discriminant,
the image is all of GL₂. The two formulations agree by definition.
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
