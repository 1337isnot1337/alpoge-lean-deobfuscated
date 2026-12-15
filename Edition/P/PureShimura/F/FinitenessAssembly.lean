/- Reading edition
Combines definability, special point density, inertia finiteness and adapted basis inputs
to derive the main finiteness statement for the given scheme.
-/

import Mathlib
import P.PureShimura.F.FixedPointSmallVectorBounds
import P.PureShimura.B.BoundedKillingNormIntegralVectors

set_option autoImplicit false

namespace PureShimura2.GeometricPointStabilizers

theorem main_of_finiteness_inputs2 (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness) (re : AdaptedPolynomialBasis) (bs : LinearGroup.IntertwinerEntryBound) (S : Scheme2) : LinearDescentAssembly S :=
  special_points_of_inputs S idealUnit frameworkInput inertia_of_inputs (FixedPointFrames.fix_advice re bs)

end PureShimura2.GeometricPointStabilizers
