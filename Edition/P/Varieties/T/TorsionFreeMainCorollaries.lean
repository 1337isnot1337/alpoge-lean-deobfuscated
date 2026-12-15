/- Reading edition
Derives the weight-zero finiteness and Szpiro-type conclusions, including the case a equal
to one, together with the algebraic-or-independent log forms statement, from the second
effective companion result.
-/

import P.Varieties.A.AnalyticReductionAndMainResults
import P.Varieties.O.OperatorModelChainInstance

namespace ProjectiveVarieties2

theorem torsion_of_smooth_case : Torsion2 := fun a ha => (main_statements_of_tracedHeight ha (matrix_traced_height_zero2 a ha)).1

theorem finiteness_and_szpiro_one : UnitWeightCase := torsion_of_smooth_case 1 one_pos

theorem algebraic_or_independent_log_forms_zero (a : ℕ) (ha : 0 < a) : AlgebraicOrIndependentLogForms a 0 := (main_statements_of_tracedHeight ha (matrix_traced_height_zero2 a ha)).2

end ProjectiveVarieties2
