/- Reading edition
Shows that the field extension input bundle yields pointwise transport facts, including a
uniform coefficient norm bound and control of transported sections under chart changes.
-/

import P.Varieties.P.PullbackFormDefinitions
import P.Varieties.D.DbarPullbackAndNormEstimates

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties2.OperatorModel

theorem pointwise_transport_of_inputs : BaseLaws2 → PointwiseTransportFacts := by
  intro h n V _ _ _ G
  exact ⟨TauAnalytic.bound G h.hGNonneg8 h.G2 h.lefschetzTriple h.hodgeSign, fun τ W w W' φ u y hτ hφ hu h0 =>
    TauAnalytic.dbar_pullback_of_dbar_zero G h.hEstimate14 h.contractionIds h.delBarIds h.E2 hτ h.G2 hφ hu h0⟩

end ProjectiveVarieties2.OperatorModel
