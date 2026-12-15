/- Reading edition
Proves that each finite place has ideal norm at least two and takes nonzero field elements
to integral powers of that norm.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open NumberField IsDedekindDomain

theorem finite_place_norm_power : finitePlaceNormPowerStatement := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have hValuationNe : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero hValuationNe).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hValuationNe, NNReal.coe_zpow, NNReal.coe_natCast]

end ArithmeticCore.V.AuxiliaryTower
