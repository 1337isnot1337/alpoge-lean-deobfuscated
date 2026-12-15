/- Reading edition
Applies the first implication of the effective height results to transfer the torsion
statement from the effective case to the smooth case.
-/

import P.Varieties.I.IntegralOrbitIngredientsAssembly
import P.Varieties.T.TorsionCaseFromEffectiveBounds

theorem ProjectiveVarieties2.SmoothCase2.torsion_of_smooth_case : ProjectiveVarieties2.SmoothCase2.Torsion2 := ProjectiveVarieties2.W.effective_height_results.1 ProjectiveVarieties2.EffectiveCase2.torsion_of_smooth_case
