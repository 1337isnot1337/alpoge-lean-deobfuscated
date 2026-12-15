/- Reading edition
Obtains holomorphic frames for families of idempotent projectors by applying a derivation
formula from the transcendence derivation development directly to the projector data.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.H.HolomorphicProjectionFamilyLift
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel
theorem projectorHolomorphicFrame : ProjectorHolomorphicFrame := fun _ _ _ _ _ _ _ _ O P θ θ' => form_line_reduction.exists_holomorphic_frame_projector O P θ θ'
end ProjectiveVarieties2.OperatorModel
