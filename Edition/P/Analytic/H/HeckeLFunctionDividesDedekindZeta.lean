/- Reading edition
P.M60344 · What does it mean for a Hecke L-function to divide a Dedekind zeta function?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 5).
Imports `P.M33870` (`P.Analytic.H.HeckeCharactersAndAnalyticHypotheses`, line 2) and `P.M20871`
(`P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH`, line 3, unused in the body).

Single definition: `dividesDedekindZeta` (`w305961`, source lines 12–17).
Given number fields `K, M : Type` (no `[Algebra K M]` hypothesis connects `K` and `M`) and
`c : HeckeCharacter K` (`w043154`), `dividesDedekindZeta c M` holds when there exist three entire
functions `f, E, g : ℂ → ℂ` (`Differentiable ℂ`, line 14) such that:
1. `f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s` for all `s : ℂ` with `1 < s.re`
   (line 15; `IsPrincipalCharacter` is `v137734`, `lSeries` is `w040367`);
2. `E s ≠ 0` for all `s : ℂ` with `0 < s.re` (line 16; `E` is permitted to vanish on `s.re ≤ 0`,
   including at `s = 0`);
3. `f s * g s = E s * ((s - 1) * dedekindZeta M s)` for all `s : ℂ` with `1 < s.re` (line 17).
The quotient cofactor `g` is only required to be entire (it may vanish in `0 < s.re`). Allowing the
nonvanishing unit factor `E` on `0 < s.re` absorbs finitely many local Euler factors
`1 - c(v) * N(v)^(-s)` when characters agree away from a finite set (`P.M91847`). No theorems are
proved in this module.

Small-case check: when `M = K` and `c` is the trivial character (so `c.IsPrincipalCharacter` holds and
`c.lSeries s = dedekindZeta K s` for `1 < s.re`), pairing the entire continuation `f` of
`(s - 1) * dedekindZeta K s` with the constant functions `E = 1` and `g = 1` satisfies all three
conditions (`E s = 1 ≠ 0` on `0 < s.re`).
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
    (∀ s : ℂ, 1 < s.re → f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end Deduction2.ZetaDivisibility
