/- Reading edition
Restates the torsion results separately for the effective and smooth cases in a common
results namespace.
-/

import P.AdditionalResults.T.TorsionAndQuantitativeConsequences
import P.AdditionalResults.S.SmoothCaseTorsionFromEffectiveCase

namespace TorsionResults
theorem effective_case_torsion : ProjectiveVarieties2.EffectiveCase2.Torsion2 := ProjectiveVarieties2.EffectiveCase2.torsion_of_smooth_case
theorem smooth_case_torsion : ProjectiveVarieties2.SmoothCase2.Torsion2 := ProjectiveVarieties2.SmoothCase2.torsion_of_smooth_case
end TorsionResults
