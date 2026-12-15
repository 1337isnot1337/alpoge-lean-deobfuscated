/- Reading edition
Combines the closed Dedekind-form Artin holomorphy with the zeta quotient reductions to
prove the Dedekind conjecture and its intermediate field variant.
-/

import P.Zeta.C.ClosedArtinHolomorphy
import P.Zeta.D.DedekindZetaQuotients

namespace ZetaTheory.DedekindResults

theorem quotientIdentity : zetaQuotientEntire :=
  ZetaQuotients.dedekind_conjecture_of_holomorphy Closed2.artin_holomorphy_dedekind_of_hyps

theorem compositumIdentity : zetaCompositumIntersectionEntire :=
  ZetaQuotients.dedekind_variant_of_holomorphy Closed2.artin_holomorphy_dedekind_of_hyps

end ZetaTheory.DedekindResults
