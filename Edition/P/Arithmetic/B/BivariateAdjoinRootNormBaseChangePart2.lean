/- Reading edition
Specializes compatibility of the adjoin-root norm with ring homomorphisms to coefficient
maps between bivariate polynomial rings for a monic defining polynomial.
-/

import P.Arithmetic.H.HeightBoundReductionFrameworkPart2
import P.Arithmetic.A.AdjoinRootNormBaseChange

namespace ArithmeticCore.D
open Polynomial

theorem map_bivariate_adjoin_root_norm : NormMapCommutesStatement := by
  intro R S _ _ φ G H hG
  exact map_adjoin_root_norm_mk (MvPolynomial.map φ) hG H

end ArithmeticCore.D
