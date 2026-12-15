/- Reading edition
Proves that the product of the linear factors X − i for natural numbers i below J is
separable over ℚ and has degree J.
-/

module

public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

open Polynomial

theorem consecutive_roots_separable_and_degree : InitialSegmentSeparableDegree := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [initialSegmentPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end ArithmeticResults
