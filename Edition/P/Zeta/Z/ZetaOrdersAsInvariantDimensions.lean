/- Reading edition
Applies a prior reduction to obtain a finite dimensional complex representation whose
fixed subspace dimensions recover the specified analytic orders at points other than one.
-/

import P.Zeta.C.ClosedArtinHolomorphy
import P.Zeta.H.HolomorphyFromArtinStatement

namespace ZetaTheory.ZetaOrderRepresentation

theorem exists_representation_for_zeta_orders : dedekindZeroOrderRealization :=
  ArtinHolomorphy3.holomorphy_of_artinStatement ZetaTheory.Closed2.artin_holomorphy_dedekind_of_hyps

end ZetaTheory.ZetaOrderRepresentation
