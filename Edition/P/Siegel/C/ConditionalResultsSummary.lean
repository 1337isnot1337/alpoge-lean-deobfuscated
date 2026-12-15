/- Reading edition
Bundles the main conditional implications of the development into one conjunction,
recording which auxiliary hypotheses yield each descent, conductor, embedding, and field
enlargement statement.
-/

import P.Siegel.L.LocalizedHullValuations
import P.Siegel.T.ThetaCongruenceShiftRule
import P.Siegel.D.DiscriminantPrimeFactorBound

set_option autoImplicit false

namespace Siegel2.ValuationGaloisDescent
open Siegel2.uniformHeightOrSubspace
theorem all : (AdaptedProfileScheme → thetaRigidity) ∧ (F.domainAutomorphismProperties → CartanConjugacy) ∧ (F.domainAutomorphismProperties → EffectiveConductorInertiaBound) ∧ boundedCommonFieldExtension ∧ (F.domainAutomorphismProperties → PrimeSumHeightBound) ∧ (FrobeniusProjectiveFiltration.MinpolyLiftBound → FrobeniusProjectiveFiltration.hMulBound6 → DiscreteValueAndLogHeightBounds) ∧
    (FrobeniusProjectiveFiltration.uniformApprox → valuationTransfer) ∧ (BoundedGeneratorsOfTorsionField → BoundedDegreeAlgebraicRelations → FrobeniusProjectiveFiltration.uniformApprox → AdaptedProfileScheme → RelationTransferToFunctionField) ∧ FieldEnlargementBound :=
  ⟨theta_congruence_up_to_sign, exists_integral_conjugate, x_of_ground_relation_and_m, hundred_le_lam, galois_norm_prime_log_bound, val_of_cleared_denominator, local_hull_descent_theorem, exists_finite_extension2, evalRight⟩
end Siegel2.ValuationGaloisDescent
