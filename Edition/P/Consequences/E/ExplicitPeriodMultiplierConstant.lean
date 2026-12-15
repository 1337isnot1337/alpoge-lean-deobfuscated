/- Reading edition
Evaluates the auxiliary multiplier constant as 178560 and weakens the resulting bound to
obtain a positive period multiplier at most 200000 log(2M).
-/

module

public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
public import P.Consequences.E.ExplicitEllipticBoundCorollaries

@[expose] public section

namespace ArithmeticResults

open Real

private lemma log_two_aux_constant_eq : Nat.log 2 weightTwelvePairConstant = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [weightTwelvePairConstant]

private lemma period_multiplier_const_eq : explicitPeriodMultiplierConstant = 178560 := by
  rw [explicitPeriodMultiplierConstant, translateCountConstant, log_two_aux_constant_eq]

private lemma period_multiplier_of_const_le {C : ℕ} (hC : C ≤ 200000) (h : GammaZeroPeriodMultiplierBound C) : PeriodMultiplierBound := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have hLogTwoMNonneg : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' hLogTwoMNonneg

theorem period_multiplier_bound : PeriodMultiplierBound :=
  period_multiplier_of_const_le (by rw [period_multiplier_const_eq]; norm_num) explicit_period_multiplier_bound

end ArithmeticResults
