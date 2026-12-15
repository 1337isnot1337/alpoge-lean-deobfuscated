/- Reading edition
Derives a house-bounded integral basis for the plane from approximation and reduction
hypotheses, treating number fields of degree one separately.
-/

import P.NumberFields.C.ControlledIntegralPairBasisExistencePart2
import P.NumberFields.D.DegreeOneIntegralPairBasisPart2

namespace ArithmeticCore.NumberFields
open Module

theorem plane_basis_from_reduction : PlaneBasisFromReduction := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact bounded_plane_basis_of_finrank_one (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact exists_bounded_plane_basis_of_degree wide reduced h

end ArithmeticCore.NumberFields
