/- Reading edition
Proves the normalized height of a number field element is nonnegative, since it is a
nonnegative logarithmic height divided by a natural number degree.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

theorem height_nonneg_holds : NumberFieldHeightNonneg := fun _ _ _ =>
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
