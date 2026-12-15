/- Reading edition
Proves that inversion negates the projective vanishing order by applying the logarithm
identity for inverse valuations.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain

theorem projective_vanishing_order_inv : VanishingOrderInverseIdentity := by
  intro F _ _ v x
  unfold projectiveVanishingOrder
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end ArithmeticCore.ProjectiveVanishingOrders
