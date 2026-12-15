/- Reading edition
Reexports the previously established torsion statements for the special case and the field
case of the height bounds.
-/

import P.AdditionalResults.E.EffectiveAndSmoothTorsion
import P.Varieties.R.ReductionInputAssembly
import P.AdditionalResults.F.FieldCaseTorsionFromSmoothCase

namespace TorsionResults.T
theorem special_case_torsion : ProjectiveVarieties2.ProjectiveFiniteness.Torsion2 := ProjectiveVarieties2.ProjectiveFiniteness.torsion_of_smooth_case
theorem field_case_torsion : ProjectiveVarieties2.FieldCase2.Torsion2 := ProjectiveVarieties2.FieldCase2.torsion_of_smooth_case
end TorsionResults.T
