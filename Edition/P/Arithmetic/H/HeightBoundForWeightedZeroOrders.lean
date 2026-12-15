/- Reading edition
Derives the weighted zero order bound from the pole order bound by inversion and
invariance of logarithmic height.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real Module StatementData Height

theorem zero_order_sum_le_height_of_pole_bound : ∀ (_ : PoleSumHeightBound) (_ : VanishingOrderInverseIdentity), ZeroSumHeightBound := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end ArithmeticCore.ProjectiveVanishingOrders
