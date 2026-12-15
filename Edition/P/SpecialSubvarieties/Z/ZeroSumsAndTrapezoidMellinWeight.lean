/- Reading edition
Defines a growth condition of order 3/2, multiplicity-weighted sums over the zeros of an
entire function, and a trapezoidal test function together with its Mellin transform on [1,
x].
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2
namespace Core

open Complex

def hasThreeHalvesOrderGrowth (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

noncomputable def zeroMultiplicitySum (F : ℂ → ℂ) (g : ℂ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ

noncomputable def zeroMultiplicitySumReal (F : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ

noncomputable def trapezoidWeight (x t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (x - 2) * (t - 1) else if t ≤ x then x - t else 0

noncomputable def trapezoidMellin (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..x, ((trapezoidWeight x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

end Core
end Deduction2
