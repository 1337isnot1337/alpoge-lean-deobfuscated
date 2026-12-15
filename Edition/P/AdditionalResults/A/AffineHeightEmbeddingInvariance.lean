/- Reading edition
Specializes an existing height invariance result to show that field embeddings between
characteristic zero fields preserve affine height.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyHeightBoundAssembly
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

theorem affine_height_embedding_invariant : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.AffineHeightEmbeddingInvariant2 :=
  fun F E _ _ _ _ φ x => CyclicIsogenyBounds.G.affine_height_map F E φ x

end CyclicIsogenyBounds.PeriodMethod
