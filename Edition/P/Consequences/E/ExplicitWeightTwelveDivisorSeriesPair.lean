/- Reading edition
Constructs the prescribed weight-twelve pair using the cube and square of divisor q-series
with respective multipliers 240 and −504.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds
public import P.Consequences.E.EisensteinQSeriesZeroCountability

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open EisensteinCountableZeros EisensteinSeries ModularForm

theorem explicit_weight_twelve_pair : ExplicitWeightTwelvePair := by
  refine ⟨![fun q => divisorQSeries 3 240 q ^ 3, fun q => divisorQSeries 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (divisorPowerSeries 3 240 ^ 3),
      fun n => PowerSeries.coeff n (divisorPowerSeries 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact hasSum_divisorPowerSeries_pow (k := 3) (by norm_num) 240 3 hq
    · exact hasSum_divisorPowerSeries_pow (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change divisorQSeries 3 240 _ ^ 3 = _ * divisorQSeries 3 240 _ ^ 3
      rw [divisorQSeries_eq_E4, divisorQSeries_eq_E4, modularForm_transform E₄ γ τ]
      ring
    · change divisorQSeries 5 (-504) _ ^ 2 = _ * divisorQSeries 5 (-504) _ ^ 2
      rw [divisorQSeries_eq_E6, divisorQSeries_eq_E6, modularForm_transform E₆ γ τ]
      ring
  · intro i Y hY hYBound q hq
    fin_cases i
    · refine (norm_divisorQSeries_pow_le (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY hYBound
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold weightTwelvePairConstant
      push_cast
      norm_num [Nat.factorial]
    · refine (norm_divisorQSeries_pow_le (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY hYBound
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold weightTwelvePairConstant
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine homogeneous_combination_zeros_countable (u0 := fun q => divisorQSeries 3 240 q ^ 3)
      (u1 := fun q => divisorQSeries 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine zeros_of_nonzero_series_countable
        (a := fun n => ((PowerSeries.coeff n (divisorPowerSeries 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => hasSum_divisorPowerSeries_pow (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [coeff_zero_divisorPowerSeries_pow] at h0
    · refine zeros_of_nonzero_series_countable
        (a := fun n => ((PowerSeries.coeff n (divisorPowerSeries 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (divisorPowerSeries 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [coeff_zero_divisorPowerSeries_pow, coeff_one_divisorPowerSeries_pow, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (hasSum_divisorPowerSeries_pow (k := 3) (by norm_num) 240 3 hq).sub
          ((hasSum_divisorPowerSeries_pow (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end ArithmeticResults
