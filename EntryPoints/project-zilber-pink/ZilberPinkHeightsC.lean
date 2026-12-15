import Statements.ZilberPinkHeightsDefinitions
import P.SpecialSubvarieties.C.ClosedEncodingConsequences

/-!
The argument applies an imported assembly theorem to three results establishing the pure
Shimura model heights, the bounds for arbitrary pure models and the mixed Shimura
heights. Together these give the public Zilber–Pink height statement.

Source · project-zilber-pink · Statements.ZilberPinkHeightsProvedC · lines 1–5
-/

namespace ReadingEdition.ZilberPinkHeightsCAdapter

open HeightsBridge renaming
  of → assembleZilberPinkHeights
open Closed2.MainResult2 (importedPureModelHeightsProof importedPureAnyModelBoundsProof)
open Closed2.ShimuraComponentBounds.J (importedMixedShimuraHeightsProof)

theorem ZilberPinkHeightsTransfer.zilberPinkHeightsProved : ZilberPinkHeights.Statement :=
  -- The assembly theorem combines the two pure Shimura results and the mixed Shimura
  -- result into the public conjunction.
  assembleZilberPinkHeights importedPureModelHeightsProof importedPureAnyModelBoundsProof importedMixedShimuraHeightsProof

end ReadingEdition.ZilberPinkHeightsCAdapter
