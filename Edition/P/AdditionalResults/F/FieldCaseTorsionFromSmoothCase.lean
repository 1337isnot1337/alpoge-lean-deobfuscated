/- Reading edition
Apply the implication from the smooth case of the torsion bound to the field case. The
proof takes the first projection of the reduction and supplies the smooth-case theorem.
-/

import P.Varieties.G.GoodReductionMainResult
import P.AdditionalResults.S.SmoothCaseTorsionFromEffectiveCase

theorem ProjectiveVarieties2.FieldCase2.torsion_of_smooth_case : ProjectiveVarieties2.FieldCase2.Torsion2 := (ProjectiveVarieties2.F.cases_of_input_bound ProjectiveVarieties2.D.core_hypotheses.additionLawsExistIff ProjectiveVarieties2.F.good_reduction_main).1 ProjectiveVarieties2.SmoothCase2.torsion_of_smooth_case
