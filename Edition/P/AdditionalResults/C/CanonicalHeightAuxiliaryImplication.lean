/- Reading edition
Establishes the stated auxiliary proposition for canonical heights by applying an existing
result directly without additional hypotheses.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.T.ThetaNegationSymmetry
set_option autoImplicit false

theorem CanonicalHeights2.P.inv2 : CanonicalHeights2.NegationMatrixFixingTwoTorsion := CanonicalHeights2.P.ThetaNegationSymmetry.forAllThetaCoordinateModels_exists_negation_matrix
