/- Reading edition
Specializes an abc modulus at level zero and combines it with auxiliary statements to
obtain radical bounds for n! + b, aⁿ + b, and spread of factorial factorizations.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements
public import P.Consequences.A.AbcCorollariesAndEffectiveBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

theorem abc_level_zero {K : ℕ → ℕ} (hK : naturalInequalityFamily K) : AbcInequalityAt 1 (K 0) := by
  simpa using hK 0

theorem factorial_shift_radical_of_abc {K : ℕ → ℕ} (hK : naturalInequalityFamily K)
    (h₁ : RadicalFourPowLargestPrimeBound) (h₂ : LogFactorialLowerBound) (h₃ : FactorialShiftRadicalFromAbc) :
    shiftedFactorialPrimeBound (shiftedFactorialPrimeThreshold (K 0)) :=
  h₃ h₁ h₂ (K 0) (effective_powerful_fact_shifts_at one_pos (abc_level_zero hK))

theorem power_shift_radical_of_abc {K : ℕ → ℕ} (hK : naturalInequalityFamily K)
    (h₁ : RadicalFourPowLargestPrimeBound) (h₂ : PowerShiftRadicalFromAbc) :
    shiftedPowerPrimeBound (shiftedPowerPrimeThreshold (K 0)) :=
  h₂ h₁ (K 0) (effective_shifted_pow_radical_at one_pos (abc_level_zero hK))

theorem factorial_spread_of_abc {K : ℕ → ℕ} (hK : naturalInequalityFamily K)
    (h₁ : FactorialPowerIndexBound) (h₂ : ShiftedProductExpansionBound) (h₃ : HalfExponentPowerBound)
    (h₄ : FactorialIndexBoundFromEstimates) (h₅ : FactorialProductSpreadFromBound) :
    factorialFactorSpacing (factorialSpacingThreshold K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => effective_poly_factorial_bound_at (by positivity) (hK (k - 1)))

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
