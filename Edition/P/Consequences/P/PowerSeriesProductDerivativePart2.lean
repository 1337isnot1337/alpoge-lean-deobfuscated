/- Reading edition
Computes the logarithmic derivative multiplied by X for a finite product of integer powers
of power series units of the form 1 − aXᵏ.
-/

module
public import P.Consequences.L.LogDerivativeOfMonomialUnit
public import P.Consequences.E.ExtendedPeriodWeightsAndCoefficientBounds

@[expose] public section

namespace ArithmeticResults

open PowerSeries

theorem x_log_deriv_finprod_binomial_units : PowerSeriesProductLogDerivative := by
  intro A _ ι s a k e u hk hu
  rw [X_mul_derivative_eq_mul_euler_log, euler_log_derivative_prod_zpow]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, eulerLogDerivative_one_sub_monomial (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end ArithmeticResults
