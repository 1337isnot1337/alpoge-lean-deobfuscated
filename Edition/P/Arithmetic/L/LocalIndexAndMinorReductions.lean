/- Reading edition
Combines block reduction for local indices, existence of nonzero minors, maximal minor row
expansion and single-place reduction to derive a joint arithmetic implication.
-/

import P.Arithmetic.L.LocalMatrixIndexReductions

namespace ArithmeticCore.FixedDegree2

theorem single_place_index_bound_of_reduction (hA : SinglePlaceIntegralApproximation) (hP : ScalarLocalIndexFormula)
    (hU : LocalIndexUnimodularInvariance) (hB : LocalIndexBlockProduct) (hE : EliminationStatement)
    (hL4 : LocalIndexFormulaFromBlockReduction) (hSBound2 : GlobalIndexBoundFromApproximation) (hIM : InjectiveMatrixHasNonzeroMinor)
    (hEval6 : MaximalMinorRowExpansion) (hLocV : SinglePlaceReductionFromMaximalMinor) (hLogLeS : SinglePlaceBoundFromSquareMatrix) :
    SinglePlaceIndexLowerBound :=
  hLogLeS (hLocV hIM hEval6) (hSBound2 hA (hL4 hP hU hB hE))

theorem minima_product_of_strong_embedding (hF : NonsingularMixedEmbeddingBound) (hB : MinimaProductFromNonsingularEmbedding) :
    MinimaProductFromMixedEmbedding :=
  fun _ => hB hF

end ArithmeticCore.FixedDegree2
