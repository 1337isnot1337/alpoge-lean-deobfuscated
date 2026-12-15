/- Reading edition
Combines previously established ingredients, including nonvanishing of theta functions, to
prove the symplectic transformation law permuting theta coordinates up to roots of unity
and an exponential factor.
-/

module
public import P.AbelianHeights.T.ThetaCharacteristicTransformationPhases
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
public import P.AbelianHeights.T.ThetaCharacteristicAnalyticTranslation
public import P.AbelianHeights.F.FourierExpansionAndThetaSpanning
public import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem theta_symplectic_transformation : thetaFunctionTransformationLaw :=
  theta_transform_of_characteristic_act symplectic_action_well_defined theta_characteristic_analytic_laws
    theta_functions_spanned_by_basis theta_not_identically_zero

end ArithmeticCore.AbelianHeights2
