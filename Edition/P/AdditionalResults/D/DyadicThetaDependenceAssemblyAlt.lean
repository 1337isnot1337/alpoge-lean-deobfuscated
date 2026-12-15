/- Reading edition
Gives a second instance of the final assembly that derives dyadic theta dependence from
interpolation, algebraicity, Gram determinant, torsion fibre and uniform height inputs.
-/

import P.AdditionalResults.G.GenericVanishingSystemVariant
import P.AdditionalResults.T.TorsionGenerationAssemblyHelpers
import P.AdditionalResults.N.NonexceptionalPointSequences
import P.AdditionalResults.U.UniversalPolynomialCoefficients
import P.AdditionalResults.B.BoundedAlgebraicRelations
set_option autoImplicit false

namespace ValuationHeights3.P
theorem dyadic_theta_dependence_of_components (matrix_height_statement : HomogeneousReductionInterpolation) (alg : AlgebraicDependenceBound4) (reg : CommonDenominatorBound3) (ker : SmallDegreeKernelVector) (ht : uniformHeightOrSubspace) : hErrorNonneg2 :=
  uniform_tensor_bounds_of_local_inputs (adjoint_certificate_of_components matrix_height_statement alg reg) (gen alg reg ker) tagged_chain_exists (valuation_height_bound_of_uniform ht)
end ValuationHeights3.P
