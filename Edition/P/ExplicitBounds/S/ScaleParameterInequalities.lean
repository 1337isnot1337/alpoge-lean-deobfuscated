/- Reading edition
Proves identities for K.levelLambdaDivPow and K.chainSpacing. Under
K.ScaleInequalities, derives positivity, K.Q-power bounds, K.levelScale bounds
(57/100 to 64/100 of K.lambdaScale), prime-count and ⌈K.levelLambdaDivPow 4⌉₊ bounds.
-/

import P.ExplicitBounds.S.ScaleParametersAndRepresentationAxioms

noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ScaleParameters d n)

theorem scaled_lambda_eq_div_pow (i : ℕ) : K.levelLambdaDivPow i = K.lambdaScale / (K.Q : ℝ) ^ i := rfl

theorem scaled_lambda_zero : K.levelLambdaDivPow 0 = K.lambdaScale := by
  rw [scaled_lambda_eq_div_pow, pow_zero, div_one]

theorem scaled_lambda_mul (i j : ℕ) :
    K.levelLambdaDivPow i * K.levelLambdaDivPow j = K.levelLambdaDivPow (i + j) * K.lambdaScale := by
  simp only [scaled_lambda_eq_div_pow, pow_add]
  ring

theorem chain_spacing_mul_scaled_lambda (i : ℕ) :
    K.chainSpacing * K.levelLambdaDivPow i = K.levelLambdaDivPow (i + 13) * K.J := by
  simp only [scaled_lambda_eq_div_pow, chainSpacing, pow_add]
  ring

end ScaleParameters

namespace ScaleParameters.ScaleInequalities
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n} (h : K.ScaleInequalities)
include h

theorem hundred_le_q_real : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.Q_lower_bound
theorem one_le_q_real : (1 : ℝ) ≤ K.Q := by linarith [h.hundred_le_q_real]
theorem q_pos : (0 : ℝ) < K.Q := by linarith [h.hundred_le_q_real]
theorem n_le_q_real : (n : ℝ) ≤ K.Q := by exact_mod_cast h.n_le_Q
theorem q_pow_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.q_pos i
theorem one_le_q_pow_real (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_q_real
theorem q_pow_mono {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.one_le_q_real hij
theorem hundred_mul_q_pow_le_real {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.hundred_le_q_real (h.q_pow_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.q_pow_mono hij
theorem hundred_mul_q_pow_le_nat {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.hundred_mul_q_pow_le_real hij
theorem one_le_q_pow_nat (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_q_pow_real i
theorem one_le_J : 1 ≤ K.J := (h.one_le_q_pow_real 60).trans h.Q_pow_sixty_le_J
theorem j_pos : 0 < K.J := one_pos.trans_le h.one_le_J
theorem one_le_lambda : 1 ≤ K.lambdaScale := (h.one_le_q_pow_real 60).trans h.Q_pow_sixty_le_lambdaScale
theorem lambda_pos : 0 < K.lambdaScale := one_pos.trans_le h.one_le_lambda
theorem hundred_mul_div_q_pow_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.q_pow_pos j) (h.q_pow_pos i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.hundred_mul_q_pow_le_real hij) hx |>.trans_eq' (by ring)
theorem q_pow_mul_div_q_pow (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.q_pow_pos a).ne'
  have := (h.q_pow_pos i).ne'
  rw [e, pow_add]
  field_simp
theorem scaled_lambda_pos (i : ℕ) : 0 < K.levelLambdaDivPow i := div_pos h.lambda_pos (h.q_pow_pos i)
theorem scaled_lambda_antitone {i j : ℕ} (hij : i ≤ j) : K.levelLambdaDivPow j ≤ K.levelLambdaDivPow i :=
  div_le_div_of_nonneg_left h.lambda_pos.le (h.q_pow_pos i) (h.q_pow_mono hij)
theorem hundred_mul_scaled_lambda_le {i j : ℕ} (hij : i < j) :
    100 * K.levelLambdaDivPow j ≤ K.levelLambdaDivPow i :=
  h.hundred_mul_div_q_pow_le h.lambda_pos.le hij
theorem q_pow_mul_scaled_lambda {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.levelLambdaDivPow j = K.levelLambdaDivPow i :=
  h.q_pow_mul_div_q_pow _ e
theorem q_mul_scaled_lambda_succ (i : ℕ) : K.Q * K.levelLambdaDivPow (i + 1) = K.levelLambdaDivPow i := by
  simpa using h.q_pow_mul_scaled_lambda (a := 1) (i := i) rfl
theorem one_le_scaled_lambda {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.levelLambdaDivPow i :=
  ((one_le_div (h.q_pow_pos 60)).2 h.Q_pow_sixty_le_lambdaScale).trans (h.scaled_lambda_antitone hi)
theorem chain_spacing_pos : 0 < K.chainSpacing := div_pos h.j_pos (h.q_pow_pos 13)
theorem q_pow_mul_chain_spacing : (K.Q : ℝ) ^ 13 * K.chainSpacing = K.J :=
  mul_div_cancel₀ _ (h.q_pow_pos 13).ne'
theorem trace_error_le_one : K.level.stepApproximationError ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.q_pow_pos 60)).2 (h.one_le_q_pow_real 60))
theorem eta_le_one : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.q_pow_pos 60)).2 (h.one_le_q_pow_real 60))
theorem degree_budget_pos : 0 < K.D₀ := h.j_pos.trans_le h.low.2.2.1
theorem mu_nonneg : 0 ≤ K.μ := h.budgetBounds.1.trans h.budgetBounds.2.1
theorem q_pow_twenty_mul_j_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.q_pow_pos 20).le).trans h.budgetBounds.2.2).trans
    (mul_le_of_le_one_left h.mu_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.one_le_q_pow_real 20) h.one_le_J).trans h.q_pow_twenty_mul_j_le_mu
theorem lt_prime_card_of_le_budget {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.candidatePrimes.card :=
  hx.trans_lt h.cardLarge
theorem one_le_rho : 1 ≤ K.ρ := by exact_mod_cast h.one_le_lambda.trans h.low.2.2.2
theorem level_scale_sq : K.levelScale ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.kappaNonneg.trans h.kappaBounds.2.1)
theorem level_scale_bounds :
    57 / 100 * K.lambdaScale ≤ K.levelScale ∧ K.levelScale ≤ 64 / 100 * K.lambdaScale := by
  have := h.lambda_pos
  obtain ⟨h₁, h₂, h₃⟩ := h.kappaBounds
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem level_scale_pos : 0 < K.levelScale :=
  lt_of_lt_of_le (by linarith [h.lambda_pos]) h.level_scale_bounds.1
theorem n_mul_kappa_le : n * K.level.κ ≤ 2 / 5 * K.Q * K.lambdaScale ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.lambdaScale ^ 2) :=
        mul_le_mul h.n_le_q_real (h.kappaBounds.2.1.trans h.kappaBounds.2.2) K.level.kappaNonneg h.q_pos.le
    _ = _ := by ring
theorem ceil_scaled_lambda_four_bounds :
    K.levelLambdaDivPow 4 ≤ (⌈K.levelLambdaDivPow 4⌉₊ : ℝ) ∧ (⌈K.levelLambdaDivPow 4⌉₊ : ℝ) ≤ 2 * K.levelLambdaDivPow 4 ∧
      0 < ⌈K.levelLambdaDivPow 4⌉₊ ∧ ⌈K.levelLambdaDivPow 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.scaled_lambda_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.scaled_lambda_pos 4).le, h.one_le_scaled_lambda (i := 4) (by norm_num)]
  · exact ((h.scaled_lambda_antitone (Nat.zero_le 4)).trans_eq K.scaled_lambda_zero).trans h.low.2.2.2

end ScaleParameters.ScaleInequalities

end ArithBounds.PrimeFrameApproximation
