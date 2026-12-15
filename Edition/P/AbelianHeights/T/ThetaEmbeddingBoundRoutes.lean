/- Reading edition
Derives the theta embedding bound by two routes, one via a weighted dimension and height
argument and one via a linear independence counting bound.
-/

import P.AbelianHeights.T.ThetaEmbeddingAssemblyRoutes
import P.AbelianHeights.S.SiegelReductionAndWeightedCardinality
import P.AbelianHeights.T.ThetaIdealRationalityAndBaseChange
import P.AbelianHeights.T.ThetaCharacteristicNonvanishing
import P.AbelianHeights.T.ThetaLevelTwoTranslationClassification
import P.AbelianHeights.T.ThetaLevelTwoAffineRigidity
import P.AbelianHeights.T.ThetaFibreDeterminantJacobian

namespace ArithmeticCore.AbelianHeights2

theorem theta_embedding_bound_via_height (hBaseInput14 : LevelTwoThetaImageCharacterized)
    (hCD : weightedDimensionBound) : NormalizedRefAfterQuarticExtExists :=
  theta_embedding_assembly_via_height hBaseInput14 weighted_theta_eval_card_bound hCD
    ThetaNonvanishing3.theta_level_two_equiv_translate_proof ThetaNonvanishing3.theta_level_two_equiv_affine
    ThetaNonvanishing3.theta_values_not_all_zero ThetaNonvanishing3.theta_derivatives_linearIndependent
    ThetaNonvanishing3.homogeneous_vanishing_on_torsion theta_ideal_base_change_eventually
    theta_jacobian_level_condition

theorem theta_embedding_bound_via_count (hBaseInput14 : LevelTwoThetaImageCharacterized)
    (hBD : bigradedThetaDimensionBound) : NormalizedRefAfterQuarticExtExists :=
  theta_embedding_assembly hBaseInput14 hBD ThetaNonvanishing3.theta_level_two_equiv_translate_proof
    ThetaNonvanishing3.theta_level_two_equiv_affine ThetaNonvanishing3.theta_values_not_all_zero
    ThetaNonvanishing3.theta_derivatives_linearIndependent ThetaNonvanishing3.homogeneous_vanishing_on_torsion
    theta_ideal_base_change_eventually theta_jacobian_level_condition

end ArithmeticCore.AbelianHeights2
