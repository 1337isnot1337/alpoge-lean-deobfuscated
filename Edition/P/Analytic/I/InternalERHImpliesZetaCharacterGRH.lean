/- Reading edition
Deduces the generalized Riemann hypothesis for Hecke characters of the zeta corpus from
the internal extended Riemann hypothesis by converting each character and applying the
general implication.
-/

import P.Analytic.Z.ZetaCharacterCompatibility
import P.Analytic.I.InternalERHImpliesHeckeGRH
import P.Zeta.A.ArtinRiemannHypothesisStatements
import P.Zeta.H.HeckeGRHAndEulerFactors

namespace Deduction2.Compatibility

theorem heckeGRH_of_internalERH (h : ZetaTheory.internalERH) : ZetaTheory.heckeGRH :=
  fun K _ _ c => Deduction2.internalERH_implies_heckeGRH h K (fromZetaCharacter c)

end Deduction2.Compatibility
