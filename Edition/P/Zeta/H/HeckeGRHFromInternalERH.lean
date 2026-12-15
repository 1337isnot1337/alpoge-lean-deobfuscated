/- Reading edition
Derives the Hecke-type generalized Riemann hypothesis statement for all number fields by
applying the compatibility deduction from the internal ERH to its supplied proof.
-/

import P.Zeta.U.UnconditionalRiemannConsequences
import P.Analytic.I.InternalERHImpliesZetaCharacterGRH

namespace ZetaTheory.HeckeGRHProof

theorem heckeGRH_holds : heckeGRH :=
  Deduction2.Compatibility.heckeGRH_of_internalERH Consequences.erhProof

end ZetaTheory.HeckeGRHProof
