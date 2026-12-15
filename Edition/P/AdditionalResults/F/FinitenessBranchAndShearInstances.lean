/- Reading edition
Derives the finiteness branch statement from an auxiliary result, and obtains a shear with
nonzero derivative assuming unique existence of dual derivations.
-/

import Mathlib
import P.AdditionalResults.F.FrameReductionUnderBoundedShears
import P.AdditionalResults.S.ShearSelectionByDualDerivations
import P.AdditionalResults.S.ShearCoordinateChangeLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X

theorem finiteness_branch_proof : PureShimura2 := finiteness_branch_of_shear_bounds CyclicIsogenyBounds.E.noetherian_points

theorem shear_nonzero_derivative_of_dual (hGrowthEstimate8 : CyclicIsogenyBounds.E.DualDerivationsExistUnique) : ShearWithNonzeroDerivative :=
  shear_with_nonzero_derivative CyclicIsogenyBounds.E.nullstellensatz_points CyclicIsogenyBounds.E.noetherian_points hGrowthEstimate8

end CyclicIsogenyBounds.X
