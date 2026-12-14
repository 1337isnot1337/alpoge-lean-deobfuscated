import Statements.ZilberPinkHeightsDefinitions
import P.M90928

/-!
The argument applies an imported assembly theorem to three results establishing the pure
Shimura model heights, the bounds for arbitrary pure models and the mixed Shimura
heights. Together these give the public Zilber–Pink height statement.

Source · project-zilber-pink · Statements.ZilberPinkHeightsProvedC · lines 1–5
-/

namespace ReadingEdition.ZilberPinkHeightsCAdapter

open w894081 renaming
  of → assembleZilberPinkHeights
open v556251.w811610 renaming
  w799047 → importedPureModelHeightsProof,
  w701125 → importedPureAnyModelBoundsProof
open v556251.w837530.J renaming
  w580392 → importedMixedShimuraHeightsProof

theorem ZilberPinkHeightsTransfer.zilberPinkHeightsProved : ZilberPinkHeights.Statement :=
  -- The assembly theorem combines the two pure Shimura results and the mixed Shimura
  -- result into the public conjunction.
  assembleZilberPinkHeights importedPureModelHeightsProof importedPureAnyModelBoundsProof importedMixedShimuraHeightsProof

end ReadingEdition.ZilberPinkHeightsCAdapter
