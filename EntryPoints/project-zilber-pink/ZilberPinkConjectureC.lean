import Statements.ZilberPinkConjectureDefinitions
import P.M06008
import P.M08372

/-!
The proof combines the pure and mixed Shimura versions of Zilber–Pink with their
respective effective bounds on optimal subvarieties. The reverse direction of the
imported statement equivalence transfers all four results to the public conjecture.

Source · project-zilber-pink · Statements.ZilberPinkConjectureProvedC · lines 1–6
-/

namespace ReadingEdition.ZilberPinkConjectureCAdapter

open w430746 renaming
  iff → zilberPinkStatementIff
open v556251.w581521 renaming
  w418208 → importedPureShimuraZilberPink
open v556251.w175273 renaming
  w418208 → importedMixedShimuraZilberPink
open v556251.w811610 renaming
  w341522 → importedPureShimuraEffectiveBound
open v556251.w837530.J renaming
  v785543 → importedMixedShimuraEffectiveBound

-- The statement equivalence expects the pure and mixed conjectures followed by their
-- effective bounds in the same order.
theorem ZilberPinkProof.proveZilberPinkConjecture : ZilberPinkConjecture.Statement :=
  zilberPinkStatementIff.mpr ⟨importedPureShimuraZilberPink, importedMixedShimuraZilberPink, importedPureShimuraEffectiveBound, importedMixedShimuraEffectiveBound⟩

end ReadingEdition.ZilberPinkConjectureCAdapter
