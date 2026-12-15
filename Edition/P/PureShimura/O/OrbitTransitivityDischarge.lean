/- Reading edition
Proves the orbit transitivity property from the existing transitivity lemma and uses it to
remove that hypothesis from the reduction theorem.
-/

import P.PureShimura.R.ReductionFromOrbitTransitivity
import P.PureShimura.C.ConjugatedStructureConstantBound
import P.PureShimura.S.Sl2FrameExponentialCoordinates
set_option autoImplicit false
namespace PureShimura2.R
theorem orbitTransitivity_holds : orbitTransitivityUpToScale := fun _ _ _ h _ h' => (L.isActiveSlot h h').imp fun _ a => a.2
theorem cartan_embedding (reduceModHom : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) : AdaptedPolynomialBasis := reduce2 reduceModHom routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7 orbitTransitivity_holds
end PureShimura2.R
