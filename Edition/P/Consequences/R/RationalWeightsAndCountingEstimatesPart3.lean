/- Reading edition
Establishes rational truncation of weighted vector relations, a bound on linear functional
fibers in SL2 over finite fields, and an exponentially weighted divisor sum estimate.
-/

module

public import P.Consequences.W.WeightApproximationAndCountingBoundsPart2
public import P.AdditionalResults.R.RationalWeightsForLinearRelations
public import P.AdditionalResults.L.LinearFiberCountsInSL2
public import P.AdditionalResults.L.LogWeightedExponentialDivisorSums

@[expose] public section

namespace ArithmeticResults

theorem exists_rational_weighted_truncation : RationalWeightApproximation := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact ModularAction.exists_rational_weights_relation c₀ c hw hsum m₁ hk

theorem card_sl_two_linear_fiber_le : SLTwoLinearFiberCardBound := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.card_fiber_le_two_mul_sq f hf t

theorem weighted_sigma_log_sum_le : WeightedDivisorSumBound := by
  intro b hb M
  exact ArithmeticFunction.sum_sigma_log_exp_le_of_one_le hb M

end ArithmeticResults
