/- Reading edition
Establishes an explicit quotient minor height estimate and applies it to small point
counts, preperiodic point counts, elliptic torsion, and nonpreperiodic heights.
-/

import P.Arithmetic.P.PointBoundsFinalAssembly
import P.AdditionalResults.D.DynamicalBoundsFromQuotientMinors

set_option autoImplicit false

namespace DynamicalHeightBounds
open ArithmeticCore.PointBounds2

theorem quotientMinorBound_tower : QuotientMinorHeightBound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, StatementData.expTower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := quotient_reduction_holds ArithmeticCore.NumberFields.Constants2.heightScale_properties_hold _ explicit_tangent_and_radical_bounds
  simp only [three] at h
  exact h

theorem small_point_count_bound : SmallPointCountBound := small_point_count_of_quotient_minor quotientMinorBound_tower

theorem preperiodic_point_count_bound : PreperiodicPointCountBound := preperiodic_count_of_quotient_minor quotientMinorBound_tower

theorem elliptic_torsion_count_bound : EllipticTorsionCountBound := elliptic_torsion_of_quotient_minor quotientMinorBound_tower

theorem nonpreperiodic_height_lower_bound : NonpreperiodicHeightLowerBound := height_lower_of_quotient_minor quotientMinorBound_tower

end DynamicalHeightBounds
