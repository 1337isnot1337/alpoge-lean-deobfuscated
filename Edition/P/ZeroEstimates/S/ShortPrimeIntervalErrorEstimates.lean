/- Reading edition
Derives simultaneous size, interval width and error estimates from scale separation and
the assumption that P lies just above Y.
-/

module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates
namespace LocalEstimates10

private lemma binEntropy_le_two_sqrt_add_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ x = r ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hy : 0 < 1 - r ^ 2 := by linarith
  have ha : r * -Real.log r ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    have h' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hb : (1 - r ^ 2) * -Real.log (1 - r ^ 2) ≤ r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : (1 - r ^ 2) * (1 - r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hc : r ^ 2 * -Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * r)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  linarith

private lemma inv_pow_mul_pow {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ a * S⁻¹ ^ (b + a) = S⁻¹ ^ b := by
  rw [pow_add, mul_comm (S⁻¹ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, one_mul]

private lemma pow_add_mul_inv_pow {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ (b + a) * S⁻¹ ^ a = S ^ b := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, mul_one]


def threeBranchMatrices (Y : ℕ) (S : ℝ) : ℕ := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def totalLocalDefect (P n N' : ℕ) : ℝ := 2 * (P : ℝ) ^ n / N'

def entropyErrorScale (S : ℝ) (P n N' : ℕ) : ℝ :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * totalLocalDefect P n N') + 4 * totalLocalDefect P n N' * (n * Real.log P))

def globalMapDefect (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * totalLocalDefect P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (threeBranchMatrices Y S : ℝ) / Y

def globalDefectError (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * Real.sqrt (3 * globalMapDefect S P n Y N' ^ ((3 : ℝ) / 4) + globalMapDefect S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

def inverseSumScale (S : ℝ) (k : ℕ) : ℝ := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
theorem short_interval_parameter_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (hPLeYAddH : Y < P) (hPUpper2 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ threeBranchMatrices Y S ∧ threeBranchMatrices Y S ≤ P ∧ threeBranchMatrices Y S ≤ Y ∧ P ≤ Y + threeBranchMatrices Y S ∧ 4 * threeBranchMatrices Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * threeBranchMatrices Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ threeBranchMatrices Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ totalLocalDefect P n N' ∧ totalLocalDefect P n N' ≤ 1 / 8 ∧ totalLocalDefect P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ globalMapDefect S P n Y N' ∧ globalMapDefect S P n Y N' ≤ 1) ∧
    (entropyErrorScale S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * globalDefectError S P n Y N' + inverseSumScale S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / threeBranchMatrices Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / threeBranchMatrices Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at hPUpper2 ⊢
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hSMulUEqOne : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [← hu]; exact inv_pow_mul_pow hS0.ne' a b
  have hSPowMulUPow : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [← hu]; exact pow_add_mul_inv_pow hS0.ne' a b
  have hSMulUPowSucc : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hUPowAntitone : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hUPowLeOne : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have hUPowAddBound : ∀ m d : ℕ, u ^ (m + d) ≤ u ^ m * (1 / 100) ^ d := fun m d => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 d) (pow_nonneg hu0.le m)
  have hSLePowThreeHundred : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hOneLeK : (1 : ℝ) ≤ k := by linarith
  have hOneLeT : 1 ≤ t := by linarith
  have hSPowLeKT : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]
    exact mul_le_mul hk ht (by positivity) (by positivity)
  have hKPowMulSPowLeY : (k : ℝ) ^ 4 * S ^ 1000 ≤ Y := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hOneLeT) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) hSPowLeKT 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ Y := hY
  have hKLeFourthPow : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hOneLeK (by norm_num)
  have hOneLeKFourth : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hOneLeK
  have hSLePowThousand : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have hSPowThousandLeY : S ^ 1000 ≤ Y := le_trans (le_mul_of_one_le_left (by positivity) hOneLeKFourth) hKPowMulSPowLeY
  have hYPos : (0 : ℝ) < Y := by linarith
  have hOneLeY : (1 : ℝ) ≤ Y := by linarith
  have hHundredKLeY : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul hKLeFourthPow (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ Y * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := hSPowMulUPow 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_right hKPowMulSPowLeY (pow_nonneg hu0.le 200)
  have hHundredLeSPow : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have hKFourthMulHundredLe : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left hHundredLeSPow (by positivity)
  have hHundredLeYMulUPow : (100 : ℝ) ≤ Y * u ^ 200 := by linarith
  have hHundredLeYUPow : (100 : ℝ) ≤ Y * u ^ 230 := by
    have e : S ^ 1000 * u ^ 230 = S ^ 770 := hSPowMulUPow 230 770
    have e2 : (100 : ℝ) ≤ S ^ 770 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
    have hExpEqPow2 := mul_le_mul_of_nonneg_right hSPowThousandLeY (pow_nonneg hu0.le 230)
    linarith
  have hH : (threeBranchMatrices Y S : ℝ) ≤ Y * u ^ 200 := by
    rw [← hu]; exact Nat.floor_le (by positivity)
  have hYMulUPowLtHAddOne : Y * u ^ 200 < (threeBranchMatrices Y S : ℝ) + 1 := by
    rw [← hu]; exact Nat.lt_floor_add_one _
  have hOneLeH : (1 : ℝ) ≤ threeBranchMatrices Y S := by linarith
  have hKFourthMulSPowLeTwoH : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * threeBranchMatrices Y S := by linarith
  have hHLeY : (threeBranchMatrices Y S : ℝ) ≤ Y := le_trans hH (mul_le_of_le_one_right hYPos.le (hUPowLeOne 200))
  have hSPowMulUPowEqOne : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have hKFourthPowCancel : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, hSPowMulUPowEqOne, mul_one]
  have hTwoHBoundMulUPow := mul_le_mul_of_nonneg_right hKFourthMulSPowLeTwoH (pow_nonneg hu0.le 800)
  have hYLtP : (Y : ℝ) < P := by exact_mod_cast hPLeYAddH
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [hUPowLeOne 300]) hYPos.le
    linarith
  have hOneLeTwoY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hYMulNPrimePos : (0 : ℝ) < (Y : ℝ) * N' := lt_of_lt_of_le (pow_pos (by linarith) _) hq
  have hOneLeLogTwoY : 1 ≤ Real.log (2 * Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hln : ((n : ℝ) + 6) * Real.log (2 * Y) ≤ S / 2 := by
    have := Real.log_le_log (pow_pos (by linarith) (n + 6)) hq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hn : (n : ℝ) + 6 ≤ S / 2 := by
    have := mul_le_mul_of_nonneg_left hOneLeLogTwoY (by positivity : (0 : ℝ) ≤ n + 6)
    linarith
  have hNLogPLeHalfS : (n : ℝ) * Real.log P ≤ S / 2 := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hP2) (Nat.cast_nonneg n)
    have e2 : 0 ≤ Real.log (2 * Y) := by linarith
    linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' hYPos
  have hOneLeYFifth : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ hOneLeY
  have hTwoYLeScaledYFifth : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ hOneLeY (show 5 ≠ 0 by norm_num); linarith
  have hOneLeScaledYFifth : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have hOneLeTwoYPow : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ hOneLeTwoY
  have hPPowLeTwoYPow : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hN' : (2 * (Y : ℝ)) ^ n ≤ N' := le_trans (le_mul_of_one_le_right (by positivity) hOneLeScaledYFifth) hN
  have hScaledYFifthLeNPrime : 64 * (Y : ℝ) ^ 5 ≤ N' := le_trans (le_mul_of_one_le_left (by positivity) hOneLeTwoYPow) hN
  have hNPrimePos : (0 : ℝ) < N' := by linarith
  have hOneLeYMulUPow : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right hSPowThousandLeY (pow_nonneg hu0.le 1000)
    linarith
  have hUPowLeHundredth : u ^ 1000 ≤ 1 / 100 := by
    have := hUPowAntitone 1 1000 (by norm_num); rw [pow_one] at this; linarith
  have hTotalLocalDefectBound : totalLocalDefect P n N' ≤ u ^ 1000 := by
    unfold totalLocalDefect
    rw [div_le_iff₀ hNPrimePos]
    have e2 := mul_le_mul hTwoYLeScaledYFifth hPPowLeTwoYPow (by positivity) (by positivity)
    have hExpEqPow2 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) hOneLeYMulUPow
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have hLocalDefectNonneg : 0 ≤ totalLocalDefect P n N' := by unfold totalLocalDefect; positivity
  have hPPowRatioBound : 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ 4 * u ^ 1000 := by
    rw [div_le_iff₀ hYMulNPrimePos]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul hPPowLeTwoYPow (by linarith) (by positivity) (by positivity)
    have hMulBound30 := mul_le_mul_of_nonneg_left hOneLeYMulUPow hNPrimePos.le
    linarith
  have hScaledHDivYBound : 16 * (threeBranchMatrices Y S : ℝ) / Y ≤ 16 * u ^ 200 := by
    rw [div_le_iff₀ hYPos]; linarith
  have hGlobalDefectLe : globalMapDefect S P n Y N' ≤ 24 * u ^ 200 := by
    unfold globalMapDefect
    have := hUPowAntitone 200 1000 (by norm_num)
    linarith
  have hGlobalDefectNonneg : 0 ≤ globalMapDefect S P n Y N' := by unfold globalMapDefect totalLocalDefect; positivity
  have hUPowErrorBound : globalMapDefect S P n Y N' ≤ u ^ 196 := by
    have e : u ^ 200 ≤ u ^ 196 * (1 / 100) ^ 4 := hUPowAddBound 196 4
    have := pow_pos hu0 196
    linarith
  have hx0 : 0 ≤ 4 * totalLocalDefect P n N' := by linarith
  have hx1 : 4 * totalLocalDefect P n N' ≤ 4 * u ^ 1000 := by linarith
  have hsx : Real.sqrt (4 * totalLocalDefect P n N') ≤ 2 * u ^ 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (2 * u ^ 500) ^ 2 = 4 * u ^ 1000 := by ring
    rw [e]; exact hx1
  have hEntropyEstimate := binEntropy_le_two_sqrt_add_self hx0 (by linarith)
  have hinner : Real.binEntropy (4 * totalLocalDefect P n N') + 4 * totalLocalDefect P n N' * (n * Real.log P) ≤
      16 * u ^ 498 := by
    have e1 := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log P ≤ S by linarith) hx0
    have e2 := mul_le_mul_of_nonneg_right hx1 hS0.le
    have hExpEqPow2 : S * u ^ 1000 = u ^ 999 := hSMulUPowSucc 999
    have hMulBound30 := hUPowAntitone 498 500 (by norm_num)
    have hPowEq17 := hUPowAntitone 498 999 (by norm_num)
    have hPowEq14 := hUPowAntitone 498 1000 (by norm_num)
    linarith
  have hQuarterSquareBound : entropyErrorScale S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    unfold entropyErrorScale
    have hs : Real.sqrt (Real.binEntropy (4 * totalLocalDefect P n N') + 4 * totalLocalDefect P n N' * (n * Real.log P)) ≤
        4 * u ^ 249 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 249; linarith, ?_⟩
      have e : (4 * u ^ 249) ^ 2 = 16 * u ^ 498 := by ring
      rw [e]; exact hinner
    have hA : S + n + 2 ≤ 3 * S := by linarith
    have e := mul_le_mul hA hs (Real.sqrt_nonneg _) (by linarith)
    have e2 : S * u ^ 249 = u ^ 248 := hSMulUPowSucc 248
    have hExpEqPow2 := hUPowAntitone 62 248 (by norm_num)
    have hMulBound30 : u ^ 62 ≤ u ^ 60 * (1 / 100) ^ 2 := hUPowAddBound 60 2
    have hPowEq17 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have hPowEq14 := pow_pos hu0 60
    linarith
  have hrp : globalMapDefect S P n Y N' ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc globalMapDefect S P n Y N' ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hGlobalDefectNonneg hUPowErrorBound (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  have hErrorLeUPow : globalDefectError S P n Y N' ≤ 4 * u ^ 73 := by
    unfold globalDefectError
    have hs : Real.sqrt (3 * globalMapDefect S P n Y N' ^ ((3 : ℝ) / 4) +
        globalMapDefect S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2)) ≤ 2 * u ^ 73 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
      have e1 : globalMapDefect S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2) ≤ u ^ 196 * (S + 2) :=
        calc _ ≤ globalMapDefect S P n Y N' * (S + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hGlobalDefectNonneg
          _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right hUPowErrorBound (by linarith)
      have e2 : S * u ^ 196 = u ^ 195 := hSMulUPowSucc 195
      have hExpEqPow2 := hUPowAntitone 148 195 (by norm_num)
      have hMulBound30 := hUPowAntitone 148 196 (by norm_num)
      have hPowEq17 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := hUPowAddBound 147 1
      have hPowEq14 := hUPowAntitone 146 147 (by norm_num)
      have hSqExpand2 : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
      rw [hSqExpand2]
      linarith
    linarith
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht
  have hScaledUPowBound : inverseSumScale S k ≤ 20 * u ^ 298 := by
    unfold inverseSumScale
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have hKCubeDivHBound : (k : ℝ) ^ 3 / threeBranchMatrices Y S ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have hExpEqPow2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeK (by norm_num)
    linarith
  have hSqrtSumBound : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ +
      (k : ℝ) ^ 3 / threeBranchMatrices Y S)) ≤ u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / threeBranchMatrices Y S ≤ 3 * u ^ 30 := by
      have e1 := hUPowAntitone 31 300 (by norm_num)
      have e2 := hUPowAntitone 31 800 (by norm_num)
      have hExpEqPow2 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hUPowAddBound 30 1
      have hMulBound30 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have hExpEqPow2 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := hUPowAddBound 16 10
    have hMulBound30 := pow_pos hu0 16
    have hPowEq17 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [hPowEq17]
    linarith
  have hScaledKProductDivHBound : (k : ℝ) * (k + 1) / threeBranchMatrices Y S * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have hKProductDivHBound : (k : ℝ) * (k + 1) / threeBranchMatrices Y S ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have hExpEqPow2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeK (by norm_num)
      have hMulBound30 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hOneLeK (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right hKProductDivHBound (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := hUPowAntitone 10 798 (by norm_num)
    have hExpEqPow2 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := hUPowAddBound 8 2
    have hMulBound30 := pow_pos hu0 8
    linarith
  refine ⟨⟨by linarith, by linarith, hOneLeT, ?_, ?_, hPLeYAddH.le, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, hLocalDefectNonneg, by linarith, ?_, hGlobalDefectNonneg, ?_⟩,
    ⟨hQuarterSquareBound, ?_, pow_le_one₀ (by positivity) (hUPowLeOne 30), hUPowLeOne 30⟩, hSqrtSumBound, hScaledKProductDivHBound⟩
  · exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  · have e1 : (1 : ℝ) ≤ (k : ℝ) * t := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeT
    have e2 : (k : ℝ) * t ≤ ((k : ℝ) * t) ^ 300 := le_self_pow₀ e1 (by norm_num)
    linarith
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · exact_mod_cast hOneLeH
  · exact_mod_cast (show (threeBranchMatrices Y S : ℝ) ≤ P by linarith)
  · exact_mod_cast hHLeY
  · have e1 := hUPowAntitone 201 300 (by norm_num)
    have hExpEqPow2 : u ^ 201 ≤ u ^ 200 * (1 / 100) ^ 1 := hUPowAddBound 200 1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans hExpEqPow2) hYPos.le
    exact_mod_cast (show (P : ℝ) ≤ Y + threeBranchMatrices Y S by linarith)
  · have e0 : u ^ 200 ≤ 1 / 100 := by
      have := hUPowAntitone 1 200 (by norm_num); rw [pow_one] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left e0 hYPos.le
    exact_mod_cast (show 4 * (threeBranchMatrices Y S : ℝ) + k ≤ P by linarith)
  · have e1 := hUPowAntitone 231 300 (by norm_num)
    have hExpEqPow2 : u ^ 231 ≤ u ^ 230 * (1 / 100) ^ 1 := hUPowAddBound 230 1
    have hMulBound30 := mul_le_mul_of_nonneg_left (e1.trans hExpEqPow2) hYPos.le
    have hPowEq17 := mul_le_mul_of_nonneg_left hYMulUPowLtHAddOne.le (pow_nonneg hu0.le 30)
    have hSqExpand2 := hUPowLeOne 30
    linarith
  · exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ N' by linarith)
  · unfold threeBranchMatrices
    apply Nat.le_floor
    rw [hu]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 5 ≤ 1000 by norm_num); linarith
  · exact_mod_cast hPPowLeTwoYPow.trans hN'
  · exact_mod_cast (pow_le_pow_left₀ hP0.le hP2 (n + 1)).trans
      ((pow_le_pow_right₀ hOneLeTwoY (by omega)).trans hq)
  · exact hTotalLocalDefectBound.trans (hUPowAntitone 20 1000 (by norm_num))
  · have := hUPowLeOne 196; linarith
  · have e1 := hUPowAntitone 61 73 (by norm_num)
    have e2 := hUPowAntitone 61 298 (by norm_num)
    have hExpEqPow2 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := hUPowAddBound 60 1
    have hPowEq17 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have hPowEq14 := pow_pos hu0 60
    rw [hPowEq17]
    linarith

end LocalEstimates10
end ZeroEstimates
