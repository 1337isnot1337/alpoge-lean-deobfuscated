/- Reading edition
Combines the nonintegral j criterion for absence of complex multiplication over number
fields with the rational example y² = x³ − x exhibiting complex multiplication.
-/

module
public import P.Consequences.N.NonintegralJExcludesComplexMultiplicationPart2
public import P.Consequences.C.ComplexMultiplicationAtSquareLatticePart2
public import P.Consequences.E.ExplicitFullGaloisImageCriteria

@[expose] public section

namespace ArithmeticResults

theorem nonintegral_j_and_cm_example : NonintegralJAndCMExample :=
  ⟨fun _ _ _ W _ hj ↦ no_cm_of_nonintegral_j W hj, not_no_cm_of_y_sq_eq_x_cube_sub_x⟩

end ArithmeticResults
