/- Reading edition
Applies the adapted transcendence basis construction to a separating valuation witness to
establish the corresponding uniform points condition.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.V.ValuationSeparationAndAdaptedBases

set_option autoImplicit false
namespace UniformPoints2.ValuationSeparation

theorem htLower : UniformPoints2.existsPlaceWithLocalParameters := fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ ξ top _ hΔ _ ⟨O, hO, hξ, v, hVSpec⟩ => reduction_main f.tb ξ top hΔ O hO hξ v hVSpec
end UniformPoints2.ValuationSeparation
