/- Reading edition
Collects positivity, independence, change of basis and determinant bounds for Gram
matrices together with an orthonormal family attaining the pairing bound.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
import P.Hypersurfaces.C.ComplexGramDeterminantBoundsPart2

namespace SmoothHypersurfaces2.OperatorModel

theorem gram_determinant_properties : GramDeterminantProperties := fun _ _ _ _ x => ⟨firstModel.gram_det_pos_iff_linear_independent x, firstModel.gram_det_nonneg x, firstModel.gram_det_le_prod_norm_sq x, firstModel.gram_det_linear_combination x, firstModel.pair2 x, firstModel.exists_orthonormal_of_gram_det_pos x⟩

end SmoothHypersurfaces2.OperatorModel
