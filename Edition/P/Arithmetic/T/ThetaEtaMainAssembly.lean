/- Reading edition
Combines the T and S transformation laws, theta decomposition, q-expansion results,
nonvanishing, and tensor action multiplicativity to prove the full transformation and
expansion statement for theta over eta quotients.
-/

module
public import P.Arithmetic.P.PentagonalSeriesIntegerCoefficients
public import P.Arithmetic.I.IntegralQExpansionAssembly
public import P.Arithmetic.E.EtaThetaQuotientSTransformation
public import P.Arithmetic.E.EtaThetaQuotientTTransformation
public import P.Arithmetic.W.WeilRepresentationThetaAssembly
public import P.Arithmetic.P.PartialThetaInversionFormula
public import P.Arithmetic.T.ThetaModularityFromGenerators
public import P.Arithmetic.T.ThetaSeriesQExpansion
public import P.Arithmetic.T.TernaryThetaComponentNonvanishing
public import P.Arithmetic.T.ThetaComponentProductDecomposition
public import P.Arithmetic.T.ThetaComponentInversionLaw
public import P.Arithmetic.T.TensorActionIsMultiplicative

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

theorem theta_eta_transformation_expansion : ArithmeticResults.ThetaEtaTransformationAndExpansion :=
  theta_transformation_assembly theta_eta_T_transformation
    (theta_eta_S_transformation (theta_S_transformation theta_component_decomposition partial_theta_inversion))
    (integral_expansion_of_parts theta_qExpansion_exists pentagonal_expansion)
    (theta_component_nonvanishing theta_qExpansion_exists)
    (invariance_of_generators tensorAction_mul)

end ArithmeticCore.ExtendedVars.HasNormalizerImage
