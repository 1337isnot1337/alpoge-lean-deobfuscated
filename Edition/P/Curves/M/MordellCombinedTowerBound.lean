/- Reading edition
Combines the imported completeness input, Weil discriminant bounds, and the Mordell level
estimate to prove the combined Mordell bound with a tower function, and deduces a
corollary.
-/

import P.Curves.E.ExplicitAckermannConductorBounds
import P.Arithmetic.S.StagedHypothesisAssembly

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

theorem importedSharpMordellAllWithNestedBound : EffectiveHeightConductorBound (nestedBound2 24) :=
  combined_bound_of_complete_family importedComplete importedWeilOfDiscs effective_conductor_bound

theorem importedSharpMordellAll : FamilyHeightConductorBound := epsilon_bound_of_combined_bound importedSharpMordellAllWithNestedBound

end ArithmeticCore.SmoothCurveData
