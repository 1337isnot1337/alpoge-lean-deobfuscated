/- Reading edition
Assembles earlier results to show for each genus some level-congruence symplectic matrix
admits a multiplier whose square equals the automorphy determinant.
-/

module
public import P.AbelianHeights.T.ThetaTransformLevelTwoGenerators
public import P.AbelianHeights.T.ThetaMultiplierSquareDeterminantPart2
public import P.AbelianHeights.S.SymplecticTransformationFactorComposition
public import P.AbelianHeights.L.LevelTwoSymplecticGeneration
public import P.AbelianHeights.T.ThetaUpperUnipotentInvariance
public import P.AbelianHeights.T.ThetaLowerUnipotentTransformation
public import P.AbelianHeights.U.UnimodularThetaTransformationPart2

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem theta_multiplier_square_root : existsNormalizedThetaMultiplier :=
  theta_level_two_transform2 theta_multiplier_sq_eq_const_det transformation_factor_mul
    level_two_symplectic_generation upper_unipotent_theta_transform
    lower_unipotent_theta_transform block_diagonal_theta_multiplier_sq

end ArithmeticCore.AbelianHeights2
