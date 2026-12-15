/- Reading edition
States that a holomorphic period one function on the upper half plane bounded on a
vertical strip factors through e^{2πiu} via a holomorphic function on the unit disc.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.VanishingViaDecay

open Metric

def PeriodicBoundedQExpansion : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f upperHalf → (∀ u ∈ upperHalf, f (u + 1) = f u) →
    (∀ u ∈ upperHalf, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ upperHalf, g (expTwoPiI u) = f u

end ModularUnlikelyIntersections.I.VanishingViaDecay
