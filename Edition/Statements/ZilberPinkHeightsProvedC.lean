/- Reading edition
The argument applies an imported assembly theorem to three results establishing the pure
Shimura model heights, the bounds for arbitrary pure models and the mixed Shimura heights.
Together these give the public Zilber–Pink height statement.
-/

import Statements.ZilberPinkHeightsDefinitions
import P.SpecialSubvarieties.C.ClosedEncodingConsequences

theorem ZilberPinkHeightsTransfer.published_result : ZilberPinkHeights.Statement :=
  HeightsBridge.of Closed2.MainResult2.importedPureModelHeightsProof Closed2.MainResult2.importedPureAnyModelBoundsProof Closed2.ShimuraComponentBounds.J.importedMixedShimuraHeightsProof
