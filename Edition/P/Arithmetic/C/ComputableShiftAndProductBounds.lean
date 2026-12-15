/- Reading edition
Combines radical, logarithmic and shifted product estimates to obtain three explicit
bounds and proves their parameter functions computable for computable input constants.
-/

module
public import P.Arithmetic.A.AbcModulusConsequences
public import P.Arithmetic.R.RadicalBoundByLargestPrimeFactor
public import P.Arithmetic.L.LogFactorialLowerBound
public import P.Arithmetic.L.LogarithmicThresholdForIntegerShifts
public import P.Arithmetic.S.ShiftedPowerExponentEstimates
public import P.Arithmetic.S.ShiftedProductLinearRemainder
public import P.Arithmetic.E.ExponentialBoundByHalfPowers
public import P.Arithmetic.C.CenteredShiftFactorialIndexBound
public import P.Arithmetic.F.FactorialProductSpreadProof
public import P.Arithmetic.P.PrimeFactorThresholdPrimitiveRecursion
public import P.Arithmetic.F.FactorialFactorSpacingComputability

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

theorem shift_threshold_bound {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    shiftedFactorialPrimeBound (shiftedFactorialPrimeThreshold (K 0)) :=
  factorial_shift_radical_of_abc hK radical_le_four_pow_largest_prime log_factorial_lower_bound
    shift_bound_of_radical_and_log

theorem shifted_power_threshold_bound {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    shiftedPowerPrimeBound (shiftedPowerPrimeThreshold (K 0)) :=
  power_shift_radical_of_abc hK radical_le_four_pow_largest_prime shifted_power_bound_of_radical

theorem product_sum_threshold_bound {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    factorialFactorSpacing (factorialSpacingThreshold K) :=
  factorial_spread_of_abc hK factorial_power_lt_twice_nat_abs shifted_prod_remainder_bound half_exponent_power_bound
    factorial_index_bound_of_estimates factorial_product_spread_proof

theorem threshold_functions_computable {K : ℕ → ℕ} (hK : Computable K) :
    Computable (shiftedFactorialPrimeThreshold (K 0)) ∧ Computable₂ (shiftedPowerPrimeThreshold (K 0)) ∧
      Computable (factorialSpacingThreshold K) := by
  obtain ⟨hF, hP⟩ := prime_factor_thresholds_primrec
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    factorial_spacing_bounds_computable.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
