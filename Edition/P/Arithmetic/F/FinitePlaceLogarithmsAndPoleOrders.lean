/- Reading edition
Expresses a finite absolute value as a power of the ideal norm and identifies its positive
logarithm with the weighted pole order.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real

private theorem finite_place_eq_norm_pow_neg_order2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v x) := by
  have hValNe24 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', projectiveVanishingOrder, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ hValNe24]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log hValNe24⟩
  revert hValNe24
  rw [← hk]
  intro hValNe24
  rfl

theorem poslog_eq_pole_order_mul_log_norm : FinitePlacePosLogFormula := by
  intro F _ _ v x hx
  have hN : 0 ≤ logNorm2 v := by
    unfold logNorm2
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [finite_place_eq_norm_pow_neg_order2 v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end ArithmeticCore.ProjectiveVanishingOrders
