/- Reading edition
Establishes exponent bookkeeping and eventual tower shift bounds along the scale filter,
giving approximation of tower generators by projected combinations of lower levels with
errors controlled by inverse logarithmic powers.
-/

module

public import P.PrimeCoordinates.E.EntropyBoundsAndBoxCutApproximationPart2
import P.PrimeCoordinates.D.DigitCarryShiftDistanceBoundsPart2
import P.PrimeCoordinates.R.ResidueSplittingProjectionEstimatesPart2
import P.PrimeCoordinates.U.UpperScaleNormBoundsAndLiftExistencePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone TowerApproximation

private theorem ex_eq_succ_add_two {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem exponent_sub_one_add_one (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem exponent_succ_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem base_le_budget_succ (s : Sc) (n C₀ k : ℕ) : s.base_proof n C₀ ≤ s.budget n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem sqrt_lam_sq_div_rho_even {s : Sc} {n C₀ p : ℕ} (h : ParameterSet s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.rho2 (2 * a)) = s.invLogPow a * s.lam := by
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  rw [(h.rho_one_le_and_coe _).2, Sc.invLogPow, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.eventually_lam_pos).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem eventually_next_budget_bound : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → W.M.F), TaggedSlotIndex T j δ yo →
    ApproxPrimeShift T s j δ (s.budget n C₀ (ex n j)) yo →
    TowerShiftBounds T j (10 * δ + 1) (2 * s.budget n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [eventually_good_prime_parameters n h₀, eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀)]
    with s hN hConstantCase2 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.log_card_budget_le_J (exponent_succ_le n j)
  have hExistsE : ∀ Y : SampleDomain → ZMod (s.budget n C₀ (ex n j)), Uniform2 Y → ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n),
      Uniform2 E ∧ prob (fun ω => E ω ≠ project2 _ (lift2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (hConstantCase2 _ Y (by rw [exponent_sub_one_add_one n j]; exact base_le_budget_succ s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, hNondegE, -⟩ := exists_nondegenerate_indep (ZMod (s.budget n C₀ (ex n j + 1)))
      (Z := fun _ : SampleDomain => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', hEPrimeNondegenerate, hEPrimeIndep⟩ := exists_nondegenerate_indep (ZMod (s.budget n C₀ (ex n j + 1))) hNondegE.1
    exact dist_nonneg.trans (hS.up E' E (nondegenerate_pair_linear_forms hEPrimeNondegenerate hNondegE hEPrimeIndep))
  have hm : (2 * s.budget n C₀ (ex n (j + 1) + 1) : ℝ) / s.budget n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.eventually_div_le_add (Nat.cast_pos.2 (by have := s.two_le_budget n C₀ (ex n j); omega))
      (by rw [ex_eq_succ_add_two hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (dist_prime_power_shift_le h hj hq hS hP hExistsE hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (dist_neg_prime_lift_shift_box_le h hj hq hS hP hExistsE (by rw [exponent_sub_one_add_one n j]; exact h.prime_pow_div_budget_le_inv_fifth _) hu).trans
    (by linarith)

theorem exists_scales_for_nondegenerate_pair (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1)
    [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → W.M.F)
    (X : SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) (X' : SampleDomain → ZMod (s.budget n C₀ (ex n (j + 1) + 1))),
    TaggedSlotIndex T j (s.invLogPow a * s.lam) yo →
    TowerShiftBounds T j (s.invLogPow a * s.lam) (2 * s.budget n C₀ (ex n (j + 1) + 1)) yo →
    Uniform2 (pair2 X X') →
    let v := stabilizerProj X' (s.rho2 r • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))
    norm2 (fixedProj v) ≤ s.invLogPow a * s.lam →
    ∃ yh, TowerSandwichBounds T j (s.invLogPow a' * s.lam) yh ∧
      ∀ E, PrimePowerApproximation s E (lift2 X') → dist v (yh E) ≤ s.invLogPow a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [eventually_good_prime_parameters n h₀, eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀), eventually_log_power_absorption 10 r (a' + 1),
    eventually_log_power_absorption 30 (2 * r + 1) r, eventually_log_power_absorption 5 0 a', eventually_invPowers_pos_antitone, eventually_one_le_invLogPow_mul_lambda (r + (2 * r + 1) + 1)]
    with s hN hConstantCase2 hScaleLe21 hFactorLe8 hPowBound33 anti h1 p W _ T j hj yo X X' hS hP hu v hWitness
  have h := hN p
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  have hl : 0 < s.lam := h.eventually_lam_pos
  have hρ := (h.rho_one_le_and_coe r).2
  have hInvLogPowLe : s.invLogPow (r + (2 * r + 1) + 1) ≤ s.invLogPow (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.rho2 r : ℝ) * (s.invLogPow (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.invLogPow (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLogPowLe (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right hScaleLe21 hl.le]
  have e₂ : √(2 * (3 * (s.rho2 r : ℝ) * s.lam * s.t) *
      (5 * ((s.rho2 r : ℝ) * (s.invLogPow (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.invLogPow (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.invLogPow (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.invLogPow r * s.lam ^ 2 := mul_le_mul_of_nonneg_right hFactorLe8 (sq_nonneg _)
      _ = _ := by rw [hr, Sc.invLogPow, Sc.invLogPow]; ring
  have e₃ : √(s.lam ^ 2 / s.rho2 r) ≤ s.invLogPow (a' + 1) * s.lam := (hr ▸ sqrt_lam_sq_div_rho_even h _).le
  have fin : 5 * (s.invLogPow (a' + 1) * s.lam) ≤ s.invLogPow a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at hPowBound33; nlinarith
  obtain ⟨hNondegX, hNondegXPrime, -⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨E₀, hNondegEZero, hEZeroIndep⟩ := (hConstantCase2 _ X' (base_le_budget_succ s n C₀ _) hNondegXPrime).2 p
  obtain ⟨yh, hm, hd⟩ := residue_zero_iff_exists_nsmul h hj (h.log_card_budget_le_J (exponent_succ_le n j)) (h.prime_pow_div_budget_le_inv_fifth _) (h.twice_prime_pow_le_budget_succ _)
    (h.rho_one_le_and_coe r).1 h1 e₁ e₂ e₃ hS hP hu hNondegEZero hEZeroIndep hWitness
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem exists_projection_approx_next_level (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1)
    [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (X' : SampleDomain → ZMod (s.budget n C₀ (ex n (j + 1) + 1))) (V : SampleDomain → ℤ),
    Uniform2 X' → Indep X' V → SizeParams s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n (j + 1))) →
    ∃ E₀, PrimePowerApproximation s E₀ (lift2 X') ∧ ∀ E, PrimePowerApproximation s E V →
      dist (stabilizerProj V (s.rho2 r • T.q j E₀ ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X' V))) (s.lambdaNNReal • T.G (j + 1) E) ≤
        s.invLogPow a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [eventually_good_prime_parameters n h₀, eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀), eventually_mul_log_pow_le_lambda 1 (2 * (a' + 1)),
    eventually_one_le_invLogPow_mul_lambda (a' + 1), eventually_log_power_absorption 4 0 a'] with s hN hConstantCase2 hl h1 hPenaltyBound p W _ T j hj X' V hNondegXPrime hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.budget n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.twice_prime_pow_le_budget_succ (ex n (j + 1)), h.prime_pow_le_succ,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have hBudgetRatioBound : (s.budget n C₀ (ex n (j + 1)) : ℝ) / s.budget n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.eventually_div_le_add (Nat.cast_pos.2 (by have := s.two_le_budget n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.powerBound3] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.budget n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, hNondegXZero, hXZeroIndep⟩ := (hConstantCase2 _ X' (base_le_budget_succ s n C₀ _) hNondegXPrime).2 p
  obtain ⟨L₀, hNondegL, hLZeroIndep⟩ := hV.2 p
  obtain ⟨E₀, hNondegEZero2, hd⟩ := is_unit_of_componentwise_is_unit h (T := T) hj (h.hLogBound8 _ (exponent_succ_le n (j + 1))) (h.prime_pow_div_budget_le_inv_fifth _)
    (by exact_mod_cast hP) (h.rho_one_le_and_coe _).1 (by rw [(h.rho_one_le_and_coe _).2]; linarith) hNondegXPrime hi hm
    hBudgetRatioBound hNondegXZero hXZeroIndep hNondegL hLZeroIndep
  refine ⟨E₀, hNondegEZero2, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at hPenaltyBound
  rw [sqrt_lam_sq_div_rho_even h]
  nlinarith [h.eventually_lam_pos]

theorem exists_pair_approx_linear_combination (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (x x' : (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : SampleDomain → ℤ) (Q : ℤ)
    (E' : SampleDomain → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantPolarFamily x → EquivariantPolarFamily x' → Le x (partitionValue W) → Le x' (partitionValue W) → Loc X → Loc Y →
    SizeParams s n C₀ (fun ω => X ω + Q * Y ω) →
    Uniform2 E' → Indep E' (fun ω => X ω + Q * Y ω) → prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_good_prime_parameters n h₀, eventually_scaled_bound_le_exception (c + 1), eventually_lambda_power_absorption 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ hConstantCase2 hEPrimeNondegenerate hi hFourMulAddLe
  have h := hN p
  obtain ⟨L₀, hNondegL, hLZeroIndep⟩ := hConstantCase2.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := exists_pair_stabilizer_proj_dist_le h hx hx' le hNondegL hLZeroIndep hEPrimeNondegenerate hi hFourMulAddLe
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (ackermann_bound_nonneg s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.t_lower_bound, h.logEventually] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end AuxiliaryTheory.PrimeCoordinates
