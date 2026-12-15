/- Reading edition
Applies the reduction from a Mordell height estimate to the source Mordell statement using
the established bound.
-/

import P.Arithmetic.R.RationalPointHeightBoundAssembly
import P.Arithmetic.W.WittVanishingTowerEstimate

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

theorem mordellProof : sourceMordell := rational_height_bound_of_witt uniform_witt_vanishing_holds

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
