/- Reading edition
Assembles the bounded center span statement and existence of compatible subspaces into the
finiteness conclusion, assuming the field automorphism extension property.
-/

import P.PureShimura.R.RationalHodgeCompatibleSubspaces
import P.PureShimura.C.CartanInvolutionOnComplexifiedHull

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2.IsAdStable
theorem bounded_center_span (a2 : Siegel2.F.GaloisTransitivity) : CenterSpannedByIntegralEigen := isBounded_iff2 a2
theorem exists_compatible_subspace : AdmissibleDecompositionExists := ex
theorem sum2 (a2 : Siegel2.F.GaloisTransitivity) : poincareSeriesConvergence := structure_bounds_of_stable_sub (isBounded_iff2 a2) ex no_abelian_ideals_of_stable_sub
end PureShimura2.BinaryPolynomial2.IsAdStable
