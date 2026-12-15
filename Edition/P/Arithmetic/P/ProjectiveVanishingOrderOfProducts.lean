/- Reading edition
Proves that the projective vanishing order of a product of two nonzero number field
elements is the sum of their orders.
-/

module
public import P.Arithmetic.E.EllipticReductionHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain

theorem projective_vanishing_order_mul : orderMulAdditive := by
  intro F _ _ v x y hx hy
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end ArithmeticCore.ProjectiveVanishingOrders
