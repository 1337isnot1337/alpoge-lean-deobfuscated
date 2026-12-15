/- Reading edition
Proves the Mordell tower bound with the iterated step function at level 24, assembled from
the imported completeness, discriminant, and level estimate inputs.
-/

import P.Curves.M.MordellCombinedTowerBound
import P.Curves.M.MinimalPairHeightExistence

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

theorem importedSharpMordellDiscWithNestedBound : SharpMordellDisc2 (nestedBound2 24) := disc_height_bound_of_disc_mordell importedComplete importedWeilOfDiscs effective_conductor_bound

end ArithmeticCore.SmoothCurveData
