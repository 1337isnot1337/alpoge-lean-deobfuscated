/- Reading edition
Derives power comparisons from Θ³⁰⁰⁰⁰⁰⁰ ≤ T and bounds logarithmic expressions involving
dyadic heights and integer exponents.
-/

module

public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4

theorem log_five_add_log_T_le_dyadic {n cS cg : ℕ} {h T : ℝ} (hT : 1 ≤ T) (hh : 1 ≤ h) (hc : cg + 1 ≤ cS)
    (hComparison5 : (cS : ℝ) * Real.log (h * T) ≤ n) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * Real.log 5 + (cg : ℝ) * Real.log T ≤ (((6 * n : ℕ) : ℝ) - 1) * Real.log 2 := by
  have hScaleAux24 := Real.log_two_gt_d9
  have hLogFiveFourthsLe : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = ((2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    norm_num at this
    linarith
  have h5 : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
    rw [← h4, ← Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLogTLeLogHT : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hcg : (cg : ℝ) ≤ cS := by exact_mod_cast (Nat.le_succ cg).trans hc
  have hA : (cg : ℝ) * Real.log T ≤ n :=
    (mul_le_mul hcg hLogTLeLogHT hLogTNonneg (Nat.cast_nonneg _)).trans hComparison5
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hMulBySuccLe := mul_le_mul_of_nonneg_left hLogFiveFourthsLe (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  have hLogTwoGapProdNonneg := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (n : ℝ) - 3) (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)
  push_cast
  rw [h5]
  nlinarith

private theorem theta_rpow_le_T_rpow {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) : Θ ^ ((3000000 : ℝ) * r) ≤ T ^ r := by
  have hThetaNonneg20 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ ((3000000 : ℝ) * r) = (Θ ^ (3000000 : ℝ)) ^ r := Real.rpow_mul hThetaNonneg20 _ _
    _ = (Θ ^ (3000000 : ℕ)) ^ r := by rw [← Real.rpow_natCast]; norm_num
    _ ≤ (Θ ^ cS) ^ r := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hΘ hc) hr
    _ ≤ T ^ r := Real.rpow_le_rpow (by positivity) hT hr

private theorem theta_pow_le_T_rpow {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) (a : ℕ) (ha : (a : ℝ) = 3000000 * r) : Θ ^ a ≤ T ^ r := by
  have h := theta_rpow_le_T_rpow hΘ hc hT hr
  rwa [← ha, Real.rpow_natCast] at h

private theorem mul_pow_le_pow_of_lt3 {Θ c : ℝ} (hΘ : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (hab : a < b) : c * Θ ^ a ≤ Θ ^ b := by
  have e : Θ ^ b = Θ ^ (b - a) * Θ ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
  rw [e]
  have h1 : Θ ≤ Θ ^ (b - a) := le_self_pow₀ hΘ (by omega)
  exact mul_le_mul_of_nonneg_right (hc.trans h1) (pow_nonneg (by linarith) _)

theorem theta_ceil_and_error_bounds {Θ T : ℝ} {cS : ℕ} (hΘ : 100 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) :
    (⌈Θ ^ 1000⌉₊ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 4 : ℝ)) ∧
      T ^ (1 / 1000 : ℝ) / 3 ≤ 2 / 5 * T ^ (1 / 1000 : ℝ) - Θ ^ 500 := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg20 : (0 : ℝ) ≤ Θ := by linarith
  have hOneLeT : (1 : ℝ) ≤ T := (one_le_pow₀ hOneLeTheta).trans hT
  have hTPos16 : (0 : ℝ) < T := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ hOneLeTheta
  have hN : (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 1000 := by
    have := Nat.ceil_lt_add_one (pow_nonneg hThetaNonneg20 1000)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Θ ^ 1500 ≤ T ^ (1 / 2000 : ℝ) := theta_pow_le_T_rpow hOneLeTheta hc hT (by norm_num) 1500 (by norm_num)
    have h2 : 2 * Θ ^ 1000 ≤ Θ ^ 1500 := mul_pow_le_pow_of_lt3 hOneLeTheta (by linarith) (by norm_num)
    linarith
  · have hs : Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 500 := by
      have e : (2 * Θ ^ 500) ^ 2 = 4 * Θ ^ 1000 := by ring
      calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ Real.sqrt ((2 * Θ ^ 500) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [e]; linarith)
        _ = 2 * Θ ^ 500 := Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg hThetaNonneg20 _))
    have hNegNineTenthsPowLe : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hNegFourFifthsPowNonneg : 0 ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg hTPos16.le _
    have hTNegNineTenthsNonneg : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos16.le _
    have hNegThreeQuartersPowEq : T ^ (-(3 / 4 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_add hTPos16]
      norm_num
    have hFourThetaPowLeTRoot : 4 * Θ ^ 700 ≤ T ^ (1 / 20 : ℝ) :=
      (mul_pow_le_pow_of_lt3 hOneLeTheta (by linarith) (by norm_num : 700 < 150000)).trans
        (theta_pow_le_T_rpow hOneLeTheta hc hT (by norm_num) 150000 (by norm_num))
    have hThetaPowNonneg : 0 ≤ Θ ^ 200 := pow_nonneg hThetaNonneg20 _
    calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ)))
        ≤ (2 * Θ ^ 500) * Θ ^ 200 * (2 * T ^ (-(4 / 5 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs hThetaPowNonneg) (by linarith) (add_nonneg hNegFourFifthsPowNonneg hTNegNineTenthsNonneg)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hThetaNonneg20 _)) hThetaPowNonneg)
      _ = (4 * Θ ^ 700) * T ^ (-(4 / 5 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := mul_le_mul_of_nonneg_right hFourThetaPowLeTRoot hNegFourFifthsPowNonneg
      _ = T ^ (-(3 / 4 : ℝ)) := hNegThreeQuartersPowEq.symm
  · have h1 : 15 * Θ ^ 500 ≤ T ^ (1 / 1000 : ℝ) :=
      (mul_pow_le_pow_of_lt3 hOneLeTheta (by linarith) (by norm_num : 500 < 3000)).trans
        (theta_pow_le_T_rpow hOneLeTheta hc hT (by norm_num) 3000 (by norm_num))
    linarith

theorem scaled_succ_mul_log_le {x threshold13 h T : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hOneLeLogHT2 : 1 ≤ Real.log (h * T)) (hKs : 1000 * ((P : ℝ) + 2) ≤ threshold13)
    (hS : threshold13 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    100 * ((h₀ : ℝ) + 1) * Real.log (h * T) ≤ n := by
  have hScaleAux24 := Real.log_two_gt_d9
  have hNPos16 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hOneLeLogX4 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log hNPos16 hn
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hHeightMulLogTwoLe : (h₀ : ℝ) * Real.log 2 ≤ Real.log 2 + P * Real.log n := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hNPos16 P).ne', Real.log_pow] at this
  have hA : (h₀ : ℝ) ≤ 1 + 2 * P * Real.log x := by
    by_contra hc
    push_neg at hc
    have m1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < Real.log 2)
    have hMeasureEq2 := mul_le_mul_of_nonneg_left hln hP0
    have hPLogXProdNonneg := mul_nonneg (mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ Real.log x))
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have hLogHTNonneg : (0 : ℝ) ≤ Real.log (h * T) := by linarith
  have hB : (h₀ : ℝ) + 1 ≤ 2 * ((P : ℝ) + 2) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * Real.log (h * T) := one_le_mul_of_one_le_of_one_le hOneLeLogX4 hOneLeLogHT2
  have hPLinearBound : 200 * ((P : ℝ) + 2) ≤ threshold13 := by linarith
  calc 100 * ((h₀ : ℝ) + 1) * Real.log (h * T)
      ≤ 100 * (2 * ((P : ℝ) + 2) * Real.log x) * Real.log (h * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hLogHTNonneg
    _ = (200 * ((P : ℝ) + 2)) * (Real.log x * Real.log (h * T)) := by ring
    _ ≤ threshold13 * (Real.log x * Real.log (h * T)) ^ 2 :=
        mul_le_mul hPLinearBound (by nlinarith) (by linarith) (by linarith)
    _ = threshold13 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
    _ ≤ n := hS

theorem scaled_mul_log_sq_le_sq {x C threshold13 h T : ℝ} {n eq : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n) (hC : 0 ≤ C)
    (heq : (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n) (hh : 1 ≤ h) (hT : 1 ≤ T) (hKs : 10 ^ 6 * C ≤ threshold13)
    (hS : threshold13 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    10 ^ 5 * (eq : ℝ) * Real.log T ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hScaleAux24 := Real.log_two_gt_d9
  have hNPos16 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hOneLeLogX4 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log hNPos16 hn
  have hEqCastNonneg : (0 : ℝ) ≤ eq := Nat.cast_nonneg _
  have hE : (eq : ℝ) ≤ 2 * C * n * Real.log x := by
    have m1 := mul_le_mul_of_nonneg_left hln (mul_nonneg hC hNPos16.le)
    have hMeasureEq2 := mul_nonneg hEqCastNonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have hTPos16 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLogTLeLogHT2 : Real.log T ≤ Real.log (h * T) := Real.log_le_log (by linarith) (by nlinarith)
  have hLogTSqLeLogHTSq : Real.log T ^ 2 ≤ Real.log (h * T) ^ 2 := pow_le_pow_left₀ hTPos16 hLogTLeLogHT2 2
  have hLogXLeSq : Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have hScaledLogHTSqNonneg : 0 ≤ 2 * 10 ^ 5 * C * Real.log (h * T) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hK : 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2 ≤ n := by
    calc 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2
        = (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x := by ring
      _ ≤ (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x ^ 2 := mul_le_mul_of_nonneg_left hLogXLeSq hScaledLogHTSqNonneg
      _ = (2 * 10 ^ 5 * C) * (Real.log x ^ 2 * Real.log (h * T) ^ 2) := by ring
      _ ≤ threshold13 * (Real.log x ^ 2 * Real.log (h * T) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = threshold13 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
      _ ≤ n := hS
  calc 10 ^ 5 * (eq : ℝ) * Real.log T ^ 2
      ≤ 10 ^ 5 * (2 * C * n * Real.log x) * Real.log (h * T) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) hLogTSqLeLogHTSq (sq_nonneg _)
          (mul_nonneg (by norm_num) (by linarith))
    _ = (n : ℝ) * (2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2) := by ring
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hK hNPos16.le
    _ = (n : ℝ) ^ 2 := by ring

end ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4
