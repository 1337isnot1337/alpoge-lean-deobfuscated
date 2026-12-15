/- Reading edition
Derives the curvature lower bound for Gram determinants of Higgs field images from
Frobenius matrix norm properties, Gram determinant facts, a weighted pairing bound and
nilpotent commutator estimates.
-/

import P.Varieties.C.CommutatorPerturbationBoundAssembly
import P.Hypersurfaces.C.CommutatorPerturbationEstimates

open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem gram_det_curvature_bound : FrobeniusMatrixProperties → GramDeterminantProperties → WeightedPairingDeterminantBound → AnalyticDeterminantSupport → NilpotentCommutatorBound → GramDetCurvatureBound := fun hFirst => fieldEmbedding.gram_det_curvature_bound_of_commutator (NormBounds5.adjoint_commutator_sq_lower_bound hFirst) hFirst

end ProjectiveVarieties2.OperatorModel
