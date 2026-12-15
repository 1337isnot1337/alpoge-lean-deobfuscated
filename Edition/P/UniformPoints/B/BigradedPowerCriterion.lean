/- Reading edition
Establishes the stated criterion for a family of graded submodules using the supplied
derivations, coordinate data and nonvanishing hypothesis.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.B.BigradedBoundsForSubmodulePowers

set_option autoImplicit false
namespace UniformPoints2.BigradedPowerBounds.C
open Coordinates4 (Qbar)

theorem bigraded_power_criterion : UniformPoints2.C.BigradedPowerContainment := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac hCoeffNe ⟨o, top, q, X, ch, hCastVal⟩ hb algRoot
  letI : Algebra Qbar K := ((algebraMap F K).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply Qbar F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact reduction_main ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 hCoeffNe o top (fun _ => rfl) ch hCastVal hb algRoot.2

end UniformPoints2.BigradedPowerBounds.C
