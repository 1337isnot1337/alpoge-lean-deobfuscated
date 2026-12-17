/- Reading edition
Applies a prior reduction to prove the realization statement: at each point other than
one, a finite dimensional complex representation exists whose invariant dimensions give
both the Artin L-function orders and the Dedekind zeta orders.
-/

import P.Zeta.C.ClosedArtinHolomorphy
import P.Zeta.H.HolomorphyFromArtinStatement

namespace ZetaTheory.ZetaOrderRepresentation

theorem exists_representation_for_zeta_orders : dedekindZeroOrderRealization :=
  ArtinHolomorphy3.holomorphy_of_artinStatement ZetaTheory.Closed2.artin_holomorphy_dedekind_of_hyps

end ZetaTheory.ZetaOrderRepresentation
