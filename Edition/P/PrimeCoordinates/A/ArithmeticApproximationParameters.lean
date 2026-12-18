/- Reading edition
For n and C₀ under Control with C₀ ≥ 10, eventually every prime p in [J^C₀,
2J^C₀] satisfies the parameter bounds. These include log(pⁿ) ≤ t², 16λ² times
the entropy error at most one, and a lower bound for each successive budget.
-/

import P.PrimeCoordinates.S.StabilizerProjectionErrorBounds
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.L.LinearApproachForwardSampleBounds
import P.PrimeCoordinates.T.TowerScaleAndBudgetBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone
structure _root_.ArithmeticCore.Scales.ParameterSet (s : Sc) (n C₀ p : ℕ) : Prop where
  ten_le_J : 10 ≤ s.J
  t_lower_bound : 2 ≤ (ArithmeticCore.Scales.scaleParam s)
  nat_succ_le_scaleParam : (n : ℝ) + 1 ≤ (ArithmeticCore.Scales.scaleParam s)
  scaleParam_le_lam : (ArithmeticCore.Scales.scaleParam s) ≤ s.lam
  sq_le : (ArithmeticCore.Scales.scaleParam s) ^ 2 ≤ s.J
  hEntropyErrorLe : 16 * s.lam ^ 2 * entropyError s ≤ 1
  hLogBound8 : ∀ k ≤ 2 * n + 51, Real.log (s.budget n C₀ k) ≤ s.J
  hLogLeSq : Real.log (p ^ n : ℕ) ≤ (ArithmeticCore.Scales.scaleParam s) ^ 2
  ratio : ∀ k, 2 * (s.budget n C₀ k : ℝ) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  budgetGrowth : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  hOneLeP : 1 ≤ p
theorem _root_.ArithmeticCore.Scales.eventually_scaled_bound_le_exception (c : ℕ)
    (hBeLower : 4 * c + 1 ≤ ArithmeticCore.Scales.ScaleConfig.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
        s.lam ^ c * entropyError s ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_entropy_error_le c (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s h h0
  clear hBeLower
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.ArithmeticCore.Scales.eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s :
        Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J,
        ArithmeticCore.Scales.ParameterSet s n C₀ p.1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_J 10 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_scaleParam (n + 1) (ArithmeticCore.Scales.nat_succ_le_T n),
    ArithmeticCore.Scales.eventually_mul_scaleParam_pow_le_lambda 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scaled_bound_le_exception 3 (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (by omega : 1 ≤ C₀),
    ArithmeticCore.Scales.eventually_mul_scaleParam_pow_le_lambda ((2 * n + 52) * ((n + 4) * C₀ +
        21)) 1 (ArithmeticCore.Scales.prod_bound_le_T n C₀) (ArithmeticCore.Scales.with_exponent_bounds
        (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_scaleParam ((n + 4) * C₀ + 21) (ArithmeticCore.Scales.n_add_four_mul_add_le_T n C₀)]
    with s hIndexJ ⟨ht, hScaleParamLeLam, hLamPowLeJ⟩ hn hsq hκ hSixteenLeLam ⟨_, hSecond8, hbase⟩ hLogBound28 hc p
  set b : ℝ := (s.baseSizeBound n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hTenMulJFifthLeTwentieth : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hTenMulJFifthLeTwentieth.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hBudgetCastEq : ∀ k, (s.budget n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.budget, hb]
  have hOneLeBPow : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hIndexJ, ht, hn, hScaleParamLeLam, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.invLambdaPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * entropyError s ≤ s.lam * s.lam ^ 2 * entropyError s := by gcongr; exact entropyError_nonneg s
      _ = s.lam ^ 3 * entropyError s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.budget n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hBudgetCastEq]; positivity) (by rw [hBudgetCastEq, pow_succ]; nlinarith [hOneLeBPow k])
      _ = (k + 1) * s.logSizeBound n C₀ := by rw [Real.log_pow, Sc.logSizeBound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.scaleParam s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSizeBound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (ArithmeticCore.Scales.scaleParam s) ^ 2 := by nlinarith
  · rw [hBudgetCastEq, hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hOneLeBPow k))]
  · rw [hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k]
namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
include h
theorem _root_.ArithmeticCore.Scales.ParameterSet.two_le_J : 2 ≤ s.J := by linarith [h.ten_le_J]
theorem _root_.ArithmeticCore.Scales.ParameterSet.log_card_prime_power_le_J [NeZero p] : Real.log (Fintype.card
    (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLeSq.trans h.sq_le
theorem _root_.ArithmeticCore.Scales.ParameterSet.inv_J_pow_nonneg_and_ten_mul_le (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧
    10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hIndexJ : 0 < s.J := by linarith [h.ten_le_J]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hIndexJ]; exact h.ten_le_J)
end ParameterSet
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
