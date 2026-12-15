/- Reading edition
Bundles the numerical constraints on scale, entropy, budget, and prime parameters into one
parameter set and shows that the constraints hold eventually along the scale filter. It
then derives many elementary consequences.
-/

module

public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

structure ParameterSet (s : Sc) (n C₀ p : ℕ) : Prop where
  powerBound3 : 10 ≤ s.J
  t_lower_bound : 2 ≤ s.t
  scaled_linear_term_le_fourth_pow : (n : ℝ) + 1 ≤ s.t
  logEventually : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  hLamAck : 16 * s.lam ^ 2 * ackermannBound2 s ≤ 1
  hLogBound8 : ∀ k ≤ 2 * n + 51, Real.log (s.budget n C₀ k) ≤ s.J
  hLogLeSq : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.budget n C₀ k : ℝ) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  budgetGrowth : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  hOneLeP : 1 ≤ p

theorem eventually_scaled_bound_le_exception (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, s.lam ^ c * ackermannBound2 s ≤ s.invLambdaPow c :=
  (eventually_entropy_error_le c).and (eventually_le_J 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, ParameterSet s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [eventually_le_J 10, eventually_admissible 4, eventually_le_log 4, eventually_le_log (n + 1), eventually_le_log (n * (C₀ + 1)),
    eventually_mul_log_pow_le_lambda (1 + (2 * n + 51) * M) 1, eventually_scaled_bound_le_exception 2, eventually_size_and_log_bounds n (by omega : 1 ≤ C₀)]
    with s hIndexJ hA h4 ht ht' hl hk ⟨hD1, hDMiddle, hDUpper2⟩ p
  obtain ⟨-, hTPowLeLam, hARemaining⟩ := hA
  set B : ℝ := (s.base_proof n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) hDUpper2
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have hBudgetEq : ∀ k, (s.budget n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.budget, B]
  have hOneLeT : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ hOneLeT (by norm_num)) hTPowLeLam
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ hOneLeT (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.invLambdaPow at hk; nlinarith
  · have hD0 : 0 ≤ s.logSizeBound n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hARemaining
    rw [pow_one] at hl
    calc Real.log (s.budget n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [hBudgetEq]; positivity)
            (by rw [hBudgetEq]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.logSizeBound n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have hLogPLe : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLogPLe (Nat.cast_nonneg n)]
  · rw [hBudgetEq, hBudgetEq, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (hBudgetEq _).symm

namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ParameterSet s n C₀ p)
include h
theorem two_le_J : 2 ≤ s.J := by linarith [h.powerBound3]
theorem eventually_lam_pos : 0 < s.lam := by linarith [h.t_lower_bound, h.logEventually]
theorem coe_level_param : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lam_pos.le
theorem eta_of_scale_bounds : 0 ≤ s.etaOfScale ∧ s.etaOfScale ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.t_lower_bound
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem upper_scale_bounds : s.lam ≤ upperScaleNN s.etaOfScale s.lam ∧ (upperScaleNN s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.eta_of_scale_bounds
  have hl := h.eventually_lam_pos
  rw [upperScaleNN, upperWindow, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem variance_le_two : dyadicScale s.etaOfScale ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.eta_of_scale_bounds
  have hq : 0 < 1 - s.etaOfScale / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem rho_one_le_and_coe (r : ℕ) : 1 ≤ s.rho2 r ∧ (s.rho2 r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.t_lower_bound])
  have h2 : (s.rho2 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem four_mul_scale_bound_le_one {ϱ : ℝ} (hGammaLe10 : ϱ ≤ 2 * s.lam) : 4 * ϱ * ackermannBound2 s ≤ 1 := by
  have hk := ackermann_bound_nonneg s
  nlinarith [h.hLamAck, mul_nonneg (sub_nonneg.2 hGammaLe10) hk,
    mul_nonneg (mul_nonneg h.eventually_lam_pos.le hk) (by linarith [h.t_lower_bound, h.logEventually] : 0 ≤ 2 * s.lam - 1)]
theorem log_card_prime_power_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.hLogLeSq.trans h.sq_le
theorem log_card_budget_le_J {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.budget n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.hLogBound8 k hk
theorem eventually_div_le_add {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.two_le_J; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem exists_rounded_average (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.powerBound3])
  have hInvJLeInvTen : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.powerBound3
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem prime_pow_le_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) n.le_succ
theorem twice_prime_pow_le_budget_succ (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.budget n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.powerBound3])
  nlinarith [h.budgetGrowth k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem prime_pow_div_budget_le_inv_fifth (k : ℕ) : (p : ℝ) ^ n / s.budget n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.two_le_J; positivity
  refine h.eventually_div_le_add (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.budgetGrowth k, mul_le_mul_of_nonneg_right h.prime_pow_le_succ this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end ParameterSet

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
