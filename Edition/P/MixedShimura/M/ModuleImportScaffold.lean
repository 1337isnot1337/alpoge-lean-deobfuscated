/- Reading edition
Sets up imports, options, namespaces and local Lie algebra instances on associative matrix
rings for a module whose substantive content is contained elsewhere.
-/

import P.MixedShimura.A.AlgebraicFunctionsOverSubfield
import P.MixedShimura.A.AnalyticityOfThetaCoordinates
import P.MixedShimura.P.ProjectiveTranscendenceDegreeLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
end MixedShimura2
