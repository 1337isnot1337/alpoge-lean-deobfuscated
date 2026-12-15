/- Reading edition
Splits according to the number field degree to deduce existence of a house-bounded plane
basis from approximation and reduction assumptions.
-/

import P.NumberFields.H.HouseBoundedBasisViaDualIdeal
import P.NumberFields.D.DegreeOneIntegralPlaneBasis

namespace ArithmeticCore.NumberFields
open Module

theorem plane_basis_from_reduction : PlaneBasisFromReduction := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact bounded_plane_basis_of_finrank_one (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact exists_bounded_plane_basis_of_degree wide reduced h

end ArithmeticCore.NumberFields
