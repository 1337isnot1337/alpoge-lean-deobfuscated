/- Reading edition
Combines leading coefficient nonvanishing, elimination certificates and several algebraic
components to show the prime Jacobian minor hypothesis implies the lifting statement.
-/

module
public import P.AbelianHeights.P.PrimalityLiftAssembly
public import P.AbelianHeights.C.ConeDatumConstruction
public import P.AbelianHeights.C.ConeModelAssembly
public import P.AbelianHeights.I.IntegralPresentationAssembly
public import P.AbelianHeights.I.IntegralClosureOfAdjoinCriterion
public import P.AbelianHeights.W.WeightedHomogeneousResultants
public import P.AbelianHeights.D.DiscriminantIntegralBasisProof
public import P.AbelianHeights.M.ModelCoordinateShiftNormalization
public import P.AbelianHeights.A.AuxiliaryEliminationAssembly

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open ModelFromCone IntegralPresentationExists

public theorem primalityImpliesLift_holds : primalityImpliesLift :=
  primalityImpliesLift.primality_implies_lift_of_parts primalityImpliesLift.cone_datum_exists (model_from_cone_of_parts lossWeight
    (integral_presentation_of_parts discriminant_integral_basis adjoin_integrally_closed_criterion discriminant_homogeneous_bound) transcendentalExtension inverse)
    exists_model_leading_coeff_ne_zero certificate_of_auxiliary_and_elimination2

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
