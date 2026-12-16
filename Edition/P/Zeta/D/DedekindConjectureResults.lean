/- Reading edition
Uses Artin meromorphy to construct entire factors for the
Dedekind zeta quotient and the compositum–intersection quotient.
-/

import P.Zeta.C.ClosedArtinHolomorphy
import P.Zeta.D.DedekindZetaQuotients

namespace ZetaTheory.DedekindResults

theorem zeta_quotient_entire : zetaQuotientEntire :=
  ZetaQuotients.dedekind_quotient_of_artin_meromorphy Closed2.artin_meromorphy

theorem compositum_intersection_quotient_entire : zetaCompositumIntersectionEntire :=
  ZetaQuotients.compositum_quotient_of_artin_meromorphy Closed2.artin_meromorphy

end ZetaTheory.DedekindResults
