/- Reading edition
Repackages number-field height results as a logarithmic radical bound for j/1728 and as an
upper bound for the height of j under an abc-type field hypothesis.
-/

module
public import P.Consequences.J.JRadicalAndExceptionalPlaceBoundsPart3
public import P.AdditionalResults.J.JInvariantHeightFromConductorBoundsPart2

@[expose] public section

namespace ArithmeticResults

theorem logRadical_j_div_1728_bound : JRadicalBound :=
  fun _ _ _ _ _ _ hj0 hj1 h6 hn hM => NumberFieldHeights.logRadical_j_div_1728_le hj0 hj1 h6 hn hM

theorem j_height_bound_of_abc_field : JHeightBoundOfSmallExceptionalPlaces :=
  fun _ _ _ _ _ habc hκ _ _ _ _ hj0 hj1 h6 hn hM hE hθ =>
    NumberFieldHeights.height_j_le habc hκ hj0 hj1 h6 hn hM hE hθ

end ArithmeticResults
