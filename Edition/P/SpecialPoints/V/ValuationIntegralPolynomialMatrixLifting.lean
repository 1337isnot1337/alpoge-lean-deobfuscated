/- Reading edition
Combines polynomial matrix degree bounds and algebraic height estimates to obtain
valuation-integral preimages of polynomial vectors under the stated valuation condition.
-/

import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.A.AlgebraicMatrixSolutionLifting

set_option autoImplicit false
namespace PureShimuraBounds2.K.everyAtom
theorem flat : valuationIntegralMatrixLifting := TriBits.flat polynomial_matrix_degree_bounds algebraic_height_properties
end PureShimuraBounds2.K.everyAtom
