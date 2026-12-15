/- Reading edition
Combines polynomial matrix degree bounds, number field estimates, height transfer and
complex equivalence and fiber results to bound minimal primes and generators of vanishing
ideals.
-/

import P.SpecialPoints.V.ValuationIntegralPolynomialMatrixLifting
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds

set_option autoImplicit false
namespace PureShimuraBounds2.K.everyAtom
theorem defectIdeal : LatticeIndexBound := SupportingConsequences.defectIdeal polynomial_matrix_degree_bounds kerFixedField coordinate_height_transfer complex_equivalence_extension complex_fiber_witnesses
end PureShimuraBounds2.K.everyAtom
