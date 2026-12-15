/- Reading edition
Exports the basic closure properties of bounded-size integer polynomials and a uniform
Nullstellensatz certificate obtained from effective Nullstellensatz, Noether normalization
and algebraic dependence degree bounds.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.P.PowerTowerBoundCalculus
import P.AdditionalResults.C.CrossRatioReductionToMatchings
import P.AdditionalResults.N.NormalizedHeightBoundTransfer
import P.AdditionalResults.E.ExplicitDynamicalConstantEstimates
import P.AdditionalResults.D.DynamicalHeightAndTorsionBounds
set_option autoImplicit false

namespace SupplementaryConsequences
open EffectiveAlgebra.Vojta
theorem shiftedVertexProduct : BoundedPolynomialCalculus := polynomial_bound_properties_hold
open EffectiveAlgebra.Nullstellensatz2 in
theorem degree_bound_of_annihilating_polynomials : UniformCertificate := uniform_nullstellensatz_certificate (effective_nullstellensatz noether_normalization algebraic_dependence_degree)
end SupplementaryConsequences
