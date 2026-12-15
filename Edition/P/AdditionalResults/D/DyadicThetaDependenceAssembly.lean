/- Reading edition
Combines homogeneous interpolation, theta algebraicity, Gram determinant bounds, twisted
torsion fibre bounds and uniform heights to prove the dyadic theta dependence statement.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.G.GenericVanishingPolynomialSystem
import P.AdditionalResults.T.TorsionGenerationAssemblyMirror
import P.AdditionalResults.N.NonexceptionalSequencesBaseField
import P.AdditionalResults.U.UniversalPolynomialCoefficientsAlt
import P.AdditionalResults.B.BoundedAlgebraicRelationsAlt
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
theorem dyadic_theta_dependence_of_components (matrix_height_statement : HomogeneousReductionInterpolation) (alg : AlgebraicDependenceBound4) (reg : CommonDenominatorBound3) (ker : SmallDegreeKernelVector) (ht : uniformHeightOrSubspace) : hErrorNonneg2 :=
  uniform_tensor_bounds_of_local_inputs (uniform_integral_adjoints_bound matrix_height_statement alg reg) (gen alg reg ker) adapted_point_extension (affine_height_comparison_of_uniform_bound ht)
end DynamicalHeightDescent.P
