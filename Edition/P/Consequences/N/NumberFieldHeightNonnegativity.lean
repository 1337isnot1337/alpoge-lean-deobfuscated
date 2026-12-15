/- Reading edition
Establishes nonnegativity of the normalized height of a number field element by dividing
its nonnegative logarithmic height by the field degree.
-/

module
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

theorem height_nonneg23 : HeightNonneg := fun _ _ _ x =>
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end ArithmeticResults
