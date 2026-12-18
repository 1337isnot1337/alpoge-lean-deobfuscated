/- Reading edition
Shows that the degree of the homogeneous binary forms parametrizing a prime ternary form
is strictly positive.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
set_option autoImplicit false

namespace SupplementaryConditions.TraceForms
open MvPolynomial ArithmeticBackground

theorem pairConsistencyIndicator.scaled_adjoint_product_nonneg {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → ArithmeticCompatibleForms κ 1} {q : ArithmeticCompatibleForms κ 2} (h : pairConsistencyIndicator m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end SupplementaryConditions.TraceForms
