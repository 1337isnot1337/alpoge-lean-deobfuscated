/- Reading edition
Combines the weighted lifting argument with exact homogeneity of Witt coordinates to
establish the required binary relation space membership.
-/

import P.ExplicitBounds.W.WeightedBinaryRelationSpaceLifting
import P.ExplicitBounds.W.WittCoordinateWeightedHomogeneity

section

namespace ArithBounds.RothTheorem2

theorem binary_relation_product_membership : graphReductionStatement := relation_product_of_witt_homogeneity witt_aeval_coeff_exact_weight

end ArithBounds.RothTheorem2
