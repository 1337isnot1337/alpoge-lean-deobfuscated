/- Reading edition
Derives the Hecke character Riemann hypothesis from the extended Riemann hypothesis for
Dedekind zeta functions by realizing each Hecke character inside a suitable extension
field.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.E.EveryHeckeCharacterDividesSomeZeta
import P.Analytic.G.GRHFromZetaDivisibility

namespace Deduction2

theorem internalERH_implies_heckeGRH : internalERH → heckeGRH := by
  intro baseType K _ _ c
  obtain ⟨M, _, _, h⟩ := Deduction2.ZetaDivisibility.exists_field_dividesDedekindZeta c
  exact Deduction2.ZetaDivisibility.satisfiesGRH_of_dividesDedekindZeta baseType h

end Deduction2
