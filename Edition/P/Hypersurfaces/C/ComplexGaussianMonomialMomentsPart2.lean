/- Reading edition
Establishes existence of a measure on each finite-dimensional complex coordinate space
with integrable mixed monomials and diagonal factorial moments.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.C.ComplexGaussianMonomialMoments
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel
theorem exists_complex_gaussian_moments : ExistsComplexFactorialMomentMeasure := GaussianMoments.all
end SmoothHypersurfaces2.OperatorModel
