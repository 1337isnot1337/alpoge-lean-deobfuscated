/- Reading edition
Collects theta identities, polynomial relations, coordinate changes and conditional
transformation results used to derive a field bound for optimal subvarieties.
-/

import P.MixedShimura.T.ThetaStatementsViaLevelThetaIdentity
import P.MixedShimura.G.GaloisRigidityOfTruncatedThetaValues
set_option autoImplicit false
theorem MixedShimura2.IsKeyConsistent.special_theta_results : MixedShimura2.Special2.ThetaAdditionFormula ∧ MixedShimura2.Special2.DerivationFromBoundedRelations ∧ MixedShimura2.Special2.LocalDerivativeMatrixBound ∧ MixedShimura2.Special2.ThetaTorsionAxiomsStatement ∧ (MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.Special2.ModularThetaTransformStatement) ∧
    (MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.Special2.GaloisThetaActionStatement) ∧ (MixedShimura2.Special2.GaloisThetaActionStatement → MixedShimura2.Special2.ThetaCongruenceRigidityStatement → MixedShimura2.Special2.ThetaFieldIntegralityStatement → Siegel2.F.domainAutomorphismProperties → MixedShimura2.Special2.ThetaFieldSeparationStatement) :=
  ⟨MixedShimura2.IsKeyConsistent.addition_formula_statement, MixedShimura2.IsKeyConsistent.polynomial_transfer_statement, MixedShimura2.IsKeyConsistent.coefficient_bound_statement, MixedShimura2.IsKeyConsistent.theta_value_property_holds, MixedShimura2.IsKeyConsistent.galois_transport_of_inputs2, MixedShimura2.IsKeyConsistent.galois_theta_action_of_inputs, MixedShimura2.IsKeyConsistent.galois_rigidity_of_inputs⟩
