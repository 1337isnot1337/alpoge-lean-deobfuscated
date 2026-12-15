/- Reading edition
Records that each Hecke modular relation is cut out by polynomials with algebraic
coefficients, using Galois equivariance of the relation and existence of translation
automorphisms.
-/

import Mathlib
import P.AdditionalResults.M.ModularRelationFieldInputs
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.C.ComplexFieldAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem field_embedding_transfer4 : ModularUnlikelyIntersections.C.FieldEmbeddingTransfer :=
  ModularUnlikelyIntersections.C.relation_defined_over_qbar_of_galois ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant ModularUnlikelyIntersections.C.exists_galois_enclosure_with_lifts

end ModularUnlikelyIntersections.C
