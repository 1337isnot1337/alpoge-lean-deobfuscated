/- Reading edition
Proves asymptotic positivity, step-size, exponential, and bracket inequalities for
prime-aligned grid parameters and sandwiches the prime power at the threshold exponent
between lo² and P times lo².
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem primeAlignedGrid_bounds (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < primeGridStep x a P ∧ primeGridStep x a P ≤ 1 / 50 ∧ 2 ≤ gridStepFactor x a ∧ 1 ≤ primeLogSteps x a P ∧ primeLogSteps x a P ≤ totalGridSteps x a q₀ P ∧
      (gridStepFactor x a : ℝ) * primeGridStep x a P ≤ 1 / 50 ∧ (gridStepFactor x a : ℝ) * primeLogSteps x a P * primeGridStep x a P = Real.log P ∧
      ((gridStepFactor x a * totalGridSteps x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((gridStepFactor x a * totalGridSteps x a q₀ P : ℕ) : ℝ) * primeGridStep x a P) ≤ Z ∧
      h * x ≤ scaledProductDivCube h x q₀ * Real.exp (((totalGridSteps x a q₀ P : ℝ) - primeLogSteps x a P) * gridStepFactor x a * primeGridStep x a P) ∧
      scaledProductDivCube h x q₀ * Real.exp (((totalGridSteps x a q₀ P : ℝ) - 1 - primeLogSteps x a P) * gridStepFactor x a * primeGridStep x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh hFiveLeP hPrimeBound hxq hParamBound => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have hFiftyLeU : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hXPowEqUFourth : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have hQZeroPos : (0 : ℝ) < q₀ := by linarith
  have hFiveLePReal : (5 : ℝ) ≤ P := by exact_mod_cast hFiveLeP
  have hPPos : (0 : ℝ) < P := by linarith
  have hPLeQZeroSq : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast hPrimeBound
  have hLogTwoLower := Real.log_two_gt_d9
  norm_num at hLogTwoLower
  have hLogTwoLeLogP : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have hLogPLeTwoLogQZero : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log hPPos hPLeQZeroSq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos hQZeroPos
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have hExpThreeLogQZero : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos hQZeroPos 3)
    rw [Real.log_pow] at this
    simpa using this
  have hExpTenLogQZero : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos hQZeroPos 10)
    rw [Real.log_pow] at this
    simpa using this
  have hLogPMulULe : Real.log P * u ≤ (primeLogSteps x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (primeLogSteps x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ primeLogSteps x a P := by
    unfold primeLogSteps
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have hUSqLe : u ^ 2 ≤ (gridStepFactor x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have hLtUSqSucc : (gridStepFactor x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ gridStepFactor x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold gridStepFactor
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have hLogRatioEq : primeGridStep x a P = Real.log P / ((gridStepFactor x a : ℝ) * primeLogSteps x a P) := rfl
  have hbase : scaledProductDivCube h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : totalGridSteps x a q₀ P =
      primeLogSteps x a P + ⌈3 * (primeLogSteps x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [hLogRatioEq, hbase, hK]
  generalize gridStepFactor x a = N at hUSqLe hLtUSqSucc hN2 ⊢
  generalize primeLogSteps x a P = m at hLogPMulULe hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = denominator4 at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have hTwoLeN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hNPos : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hDenomPos : 0 < denominator4 := by linarith
  obtain ⟨y, hYEq⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / denominator4 := ⟨_, rfl⟩
  rw [← hYEq]
  have hy0 : 0 ≤ y := by
    rw [hYEq]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) hDenomPos.le
  have hYLeCeil : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hCeilLtYAddOne : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at hYLeCeil hCeilLtYAddOne ⊢
  have hs0 : 0 < denominator4 / m := div_pos hDenomPos hm0
  have hYMulEqThreeQ : y * (denominator4 / m) = 3 * Q := by
    rw [hYEq, div_mul_div_comm, div_eq_iff (mul_ne_zero hDenomPos.ne' hm0.ne')]
    ring
  have hs : denominator4 / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left hFiftyLeU hDenomPos.le]
  have hCancelN : (N : ℝ) * (denominator4 / (N * m)) = denominator4 / m := by
    field_simp
  have hThreeQLe : 3 * Q ≤ (c : ℝ) * (denominator4 / m) := by
    rw [← hYMulEqThreeQ]
    exact mul_le_mul_of_nonneg_right hYLeCeil hs0.le
  have hcs : (c : ℝ) * (denominator4 / m) ≤ 3 * Q + denominator4 / m := by
    have h1 := mul_le_mul_of_nonneg_right hCeilLtYAddOne.le hs0.le
    rw [add_mul, hYMulEqThreeQ, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (denominator4 / m) < 3 * Q := by
    rw [← hYMulEqThreeQ]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have hOneLeUPow : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← hXPowEqUFourth]; exact hParamBound
  have hRatioPos2 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos hDenomPos (mul_pos hNPos hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos hNPos hm0)]
    linarith [mul_le_mul_of_nonneg_left hFiftyLeU hDenomPos.le, mul_le_mul_of_nonneg_right hTwoLeN hm0.le]
  · rw [hCancelN]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have hOneLeUSq : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have hNLeTwoUSq : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have hOneLeQZeroMulU : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq hFiftyLeU (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : denominator4 * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [hYEq, div_le_iff₀ hDenomPos]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * denominator4) h2]
    have hQuMono : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul hNLeTwoUSq hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have hMulBound := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (denominator4 / (N * m)) = denominator4 + c * (denominator4 / m) := by
      field_simp
    rw [ex]
    calc Real.exp (denominator4 + c * (denominator4 / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := hExpTenLogQZero
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) hOneLeUPow
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (denominator4 / (N * m)) = c * (denominator4 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (denominator4 / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← hExpThreeLogQZero]; exact Real.exp_le_exp.2 hThreeQLe) hRatioPos2.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (denominator4 / (N * m)) = (c - 1) * (denominator4 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (denominator4 / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← hExpThreeLogQZero]; exact Real.exp_lt_exp.2 hc1) hRatioPos2
      _ = h * x := by field_simp

theorem primePowerThreshold_bounds {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ primePowerThreshold lo P ∧ (P : ℝ) ^ primePowerThreshold lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hPPos : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have hLoSqPos : 0 < lo ^ 2 := by positivity
  have hCeilBound : Real.log (lo ^ 2) / Real.log P ≤ (primePowerThreshold lo P : ℝ) := Nat.le_ceil _
  have hv' : (primePowerThreshold lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have hLogPow : Real.log ((P : ℝ) ^ primePowerThreshold lo P) = (primePowerThreshold lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff hLoSqPos (by positivity), hLogPow]
    exact (div_le_iff₀ hL).1 hCeilBound
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hLogPow, Real.log_mul hPPos.ne' hLoSqPos.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end ZetaTheory.PrimeScaleAux
