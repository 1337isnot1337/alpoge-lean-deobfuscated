/- Reading edition
Defines when a Hecke character's pole-corrected L-function, entire, times some entire
function equals an entire nonvanishing factor times (s − 1)ζ_M(s) for Re s > 1.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def dividesDedekindZeta {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.isPrincipal2 then s - 1 else 1) * c.lSeries s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end Deduction2.ZetaDivisibility
