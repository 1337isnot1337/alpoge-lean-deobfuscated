/- Reading edition
Proves `frobenius_homogeneous_in_deriv_ideal`, of type
`BoundedHomogeneousDerivativeIdealLift`, from `iteratedQuadraticStep`,
`iterated_quadratic_step_add_one_le_pow`, and
`iterated_quadratic_frobenius_lift_bound`. It then proves
`signed_minor_elimination`, of type `SignedMinorEliminationSpec`, by applying
`lifted_relations_of_frobenius_deriv` to that result and to
`polynomial_combination_weight_bound`, `witt_signed_minor_properties2`,
`minimal_weight_derivative_coeff`, and `two_slot_coefficient_weight`.
-/

import P.Roth.C.CoefficientwiseFiltrationAssembly
import P.Roth.W.WittCombinationCoefficientWeights
import P.Roth.W.WittSignedMinorIdentities
import P.Roth.M.MinimalWeightWittDerivativeCoefficients
import P.Roth.W.WittPairCoefficientWeightDecomposition
import P.Arithmetic.W.WittDepthDescentAndFrobeniusLifts
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore.Roth2.Subspace2

theorem frobenius_homogeneous_in_deriv_ideal : BoundedHomogeneousDerivativeIdealLift := fun S N₁ =>
  ⟨ArithmeticCore.E.LocalCertificateExistence.iteratedQuadraticStep S N₁, ArithmeticCore.E.TowerArith.iterated_quadratic_step_add_one_le_pow S N₁, ArithmeticCore.E.LocalCertificateExistence.Induction2.iterated_quadratic_frobenius_lift_bound S N₁⟩

theorem signed_minor_elimination : SignedMinorEliminationSpec := lifted_relations_of_frobenius_deriv frobenius_homogeneous_in_deriv_ideal polynomial_combination_weight_bound witt_signed_minor_properties2 minimal_weight_derivative_coeff two_slot_coefficient_weight

end ArithmeticCore.Roth2.Subspace2
