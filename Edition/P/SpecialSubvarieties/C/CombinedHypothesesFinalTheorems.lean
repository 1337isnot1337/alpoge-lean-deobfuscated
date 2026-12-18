/- Reading edition
Combines a polynomial cut input and model coordinate bounds into the combined hypotheses,
then derives the final counting bound and effective mixed and Jacobi bounds.
-/

import P.SpecialSubvarieties.C.CombinedHypothesesFromEquations
import P.SpecialSubvarieties.P.PolynomialCutAndIndependence
import P.SpecialSubvarieties.B.BoundedLieOrbitEquationsAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem combined_hypotheses : CombinedHypotheses := combined_hypotheses_of_equations polynomial_cut_statement_holds htSpec

theorem zpow_pow_eq_one : LiftedFinitenessCount := lifted_finiteness_count_of_combined_hypotheses combined_hypotheses

theorem importedMixedShimuraEffectiveBound : EffectiveMixedZilberPink ∧ EffectiveJacobiZilberPink := combine_explicit_coordinate_bounds combined_hypotheses

end ZilberPink3.J
