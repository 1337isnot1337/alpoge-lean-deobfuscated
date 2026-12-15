/- Reading edition
Proves that applying a ring homomorphism to the five graph relations gives the graph
relations formed from the mapped coefficients and parameters.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatementsPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial

theorem map_graph_witt_family : GraphWittFamilyMap := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [auxiliaryPolynomialSystem, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end ArithmeticCore.NumberFields.CoordDual
