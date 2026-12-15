/- Reading edition
Collects the torsion result and its specialization at a = 1, together with quantitative
consequences and a conditional result combining finiteness, Szpiro, and logarithmic form
statements.
-/

import P.AdditionalResults.Z.ZeroParameterTracedHeight
import P.Varieties.T.TorsionFreeMainCorollaries

namespace TorsionResults
theorem torsion_of_smooth_case : ProjectiveVarieties2.Torsion2 := ProjectiveVarieties2.torsion_of_smooth_case
theorem finiteness_and_szpiro_one : ProjectiveVarieties2.UnitWeightCase := ProjectiveVarieties2.finiteness_and_szpiro_one
theorem quantitative_companion : ∀ a : ℕ, 0 < a → ProjectiveVarieties2.AlgebraicOrIndependentLogForms a 0 := ProjectiveVarieties2.algebraic_or_independent_log_forms_zero
theorem main_statements_of_tracedHeight : ∀ a b : ℕ, 0 < a → ProjectiveVarieties2.ExistsInvariantFormMetric a b → (ProjectiveVarieties2.EquivalentFormFiniteness a b ∧ ProjectiveVarieties2.Szpiro2 a b) ∧ ProjectiveVarieties2.AlgebraicOrIndependentLogForms a b := fun _ _ => ProjectiveVarieties2.main_statements_of_tracedHeight
end TorsionResults
