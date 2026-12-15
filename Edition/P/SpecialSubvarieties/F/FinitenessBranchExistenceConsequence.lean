/- Reading edition
Applies an existing implication to obtain the stated finiteness branch conclusion from the
supplied existence hypothesis.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSpecs
import P.PureShimura.D.DerivationsOnAdicallyCompleteRings

set_option autoImplicit false
theorem PureShimura2.extendLie.R.finiteness_consequence_of_existence (ex : PureShimura2.SquareMatrix3.ExistsComplexFrobLift) : PureShimura2.extendLie.SpecializationStatement2 := PureShimura2.extendLie.R.valuation_points_conjugate_of_frobenius ex
