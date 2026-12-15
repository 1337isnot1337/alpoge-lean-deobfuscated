import Statements.ZilberPinkConjectureDefinitions
import P.SpecialSubvarieties.C.ClosedPairedFinitenessResults
import P.SpecialSubvarieties.C.ClosedTwoVarietyResults

/-!
The proof combines the pure and mixed Shimura versions of Zilber–Pink with their
respective effective bounds on optimal subvarieties. The reverse direction of the
imported statement equivalence transfers all four results to the public conjecture.

Source · project-zilber-pink · Statements.ZilberPinkConjectureProvedC · lines 1–6
-/

namespace ReadingEdition.ZilberPinkConjectureCAdapter

open ConjectureBridge renaming
  iff → zilberPinkStatementIff
open Closed2.PureShimura2 renaming
  importedMixedShimuraZilberPink → importedPureShimuraZilberPink
open Closed2.MixedShimura3 (importedMixedShimuraZilberPink)
open Closed2.ZilberPinkCorollaries (importedPureShimuraEffectiveBound)
open Closed2.ShimuraComponentBounds.J (importedMixedShimuraEffectiveBound)

-- The statement equivalence expects the pure and mixed conjectures followed by their
-- effective bounds in the same order.
theorem ZilberPinkProof.proveZilberPinkConjecture : ZilberPinkConjecture.Statement :=
  zilberPinkStatementIff.mpr ⟨importedPureShimuraZilberPink, importedMixedShimuraZilberPink, importedPureShimuraEffectiveBound, importedMixedShimuraEffectiveBound⟩

end ReadingEdition.ZilberPinkConjectureCAdapter
