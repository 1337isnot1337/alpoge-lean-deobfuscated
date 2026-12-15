/- Reading edition
The proof combines the pure and mixed Shimura versions of Zilber–Pink with their
respective effective bounds on optimal subvarieties. The reverse direction of the imported
statement equivalence transfers all four results to the public conjecture.
-/

import Statements.ZilberPinkConjectureDefinitions
import P.SpecialSubvarieties.C.ClosedPairedFinitenessResults
import P.SpecialSubvarieties.C.ClosedTwoVarietyResults

theorem ZilberPinkConjecture2.published_result : ZilberPinkConjecture.Statement :=
  ConjectureBridge.iff.mpr ⟨Closed2.PureShimura2.importedMixedShimuraZilberPink, Closed2.MixedShimura3.importedMixedShimuraZilberPink, Closed2.ZilberPinkCorollaries.importedPureShimuraEffectiveBound, Closed2.ShimuraComponentBounds.J.importedMixedShimuraEffectiveBound⟩
