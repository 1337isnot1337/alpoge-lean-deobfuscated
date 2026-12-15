/- Reading edition
Combines displacement, logarithmic and error estimates to show that the accumulated main
term stays below a constant multiple of the product of the height, index count and
quadratic budget.
-/

module

public import Mathlib

@[expose] public section

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.ScaleBudget

theorem main_term_budget_le {T h Θ N z D ε S C : ℝ} {n M c c₀ : ℕ} (hc : 20000 ≤ c) (hc₀ : 2 * c₀ + 1 ≤ c)
    (hT : (100 : ℝ) ^ c ≤ T) (hΘ : 100 ≤ Θ) (hThetaPow5 : Θ ^ c ≤ T) (hh : T ^ c ≤ h)
    (hN1 : 1 ≤ N) (hNLe21 : N ≤ T ^ (1 / 2000 : ℝ)) (hM1 : 1 ≤ (M : ℝ)) (hM : (M : ℝ) ≤ Θ)
    (hLogTwoLe8 : Real.log 2 ≤ z) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hLogLeN2 : c * Real.log (h * T) ≤ n) (hD : 0 ≤ D) (hNDLeHalfHT : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hS : 0 ≤ S) (hSM : S ≤ M * n) (hC : 70 ≤ C) :
    (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z)
        ≤ (h * T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) +
        T ^ 6 * Real.log ((h * T) ^ 2) ≤ N * D - N * h * S * z + C * h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1) := by
  have hc0 : (20000 : ℝ) ≤ c := by exact_mod_cast hc
  have hHundredPowLeT : (100 : ℝ) ^ (20000 : ℕ) ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hHundredPowLeT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hOneLeT
  set s : ℝ := T ^ ((20000 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hTPos.le _
  have hSPowEqT : s ^ (20000 : ℕ) = T := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hTPos.le (n := 20000) (by norm_num)
  have hHundredLeS : 100 ≤ s := by
    have e : ((100 : ℝ) ^ (20000 : ℕ)) ^ ((20000 : ℝ)⁻¹) = 100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 100) (n := 20000) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) hHundredPowLeT (by norm_num : (0 : ℝ) ≤ (20000 : ℝ)⁻¹)
    rwa [e] at this
  clear hHundredPowLeT
  have hs1 : 1 ≤ s := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hu : T ^ (1 / (c : ℝ)) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by rw [one_div]; exact inv_anti₀ (by norm_num) hc0)
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hCNeZero : c ≠ 0 := by omega
  have hThetaLeS : Θ ≤ s := by
    have e := Real.pow_rpow_inv_natCast hThetaNonneg hCNeZero
    have h' := Real.rpow_le_rpow (pow_nonneg hThetaNonneg c) hThetaPow5 (inv_nonneg.2 hcpos.le)
    rw [e] at h'
    exact h'.trans (by rw [← one_div]; exact hu)
  have hn2 : (n : ℝ) ≤ 2 * s := hn.trans (by linarith)
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : (M : ℝ) ≤ s := hM.trans hThetaLeS
  have hZPos : 0 < z := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLogTwoLe8
  have hzs : z ≤ s := hz.trans hThetaLeS
  have hNLeSTenth : N ≤ s ^ 10 := by
    have e : T ^ (1 / 2000 : ℝ) = s ^ (10 : ℕ) := by
      rw [hs, ← Real.rpow_mul_natCast hTPos.le]; norm_num
    rw [e] at hNLe21; exact hNLe21
  have hSFifteenthLeT : s ^ 15 ≤ T := by rw [← hSPowEqT]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have hSFourteenLeT : 114 * s ^ 14 ≤ T := by
    have hSSixteenthLeT : s ^ 16 ≤ T := by rw [← hSPowEqT]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s ^ 16 = s ^ 2 * s ^ 14 := by ring
    have e2 : s ^ 2 = s * s := by ring
    have h2 : (100 : ℝ) * 100 ≤ s * s := mul_le_mul hHundredLeS hHundredLeS (by norm_num) hs0
    have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ s ^ 2 by linarith) (pow_nonneg hs0 14)
    linarith [pow_nonneg hs0 14]
  have hBillionLeT : (10 : ℝ) ^ 9 ≤ T := by
    have h5 : (100 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeS 5
    have hSFifthLeT : s ^ 5 ≤ T := by rw [← hSPowEqT]; exact pow_le_pow_right₀ hs1 (by norm_num)
    norm_num at h5; linarith
  have hFourSLeT : 4 * s ≤ T := by
    have : s ^ 2 ≤ T := by rw [← hSPowEqT]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s * s = s ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hHundredLeS hs0
    linarith
  have hOneLeTPowC : (1 : ℝ) ≤ T ^ c := one_le_pow₀ hOneLeT
  have hOneLeH : 1 ≤ h := hOneLeTPowC.trans hh
  have hHPos : 0 < h := by linarith
  have hTSeventhLeH : T ^ 7 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans hh
  have hOneLeHT : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHT
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hLogHTLeN : Real.log (h * T) ≤ n := le_trans (le_mul_of_one_le_left hLogHTNonneg hc1) hLogLeN2
  have hTwoCZeroAddOneLeC : ((2 * c₀ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc₀
  push_cast at hTwoCZeroAddOneLeC
  have hScaledLogHTLeN : (2 * c₀ + 1 : ℝ) * Real.log (h * T) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right hTwoCZeroAddOneLeC hLogHTNonneg) hLogLeN2
  have hLogHTSq : Real.log ((h * T) ^ 2) = 2 * Real.log (h * T) := by rw [Real.log_pow]; push_cast; ring
  have hTSixthLogHTSqLeH : T ^ 6 * Real.log ((h * T) ^ 2) ≤ h := by
    rw [hLogHTSq]
    have h1 : T ^ 6 * (2 * Real.log (h * T)) ≤ T ^ 6 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : T ^ 6 * T = T ^ 7 := by ring
    linarith
  have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogTwoLower : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 5 * n * Real.log 2 + (2 * c₀ + 1) * Real.log (h * T) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ 2 * c₀ + 1 := by positivity
    have := mul_nonneg this hLogHTNonneg
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hNNonneg) (by linarith : (0 : ℝ) ≤ Real.log 2)
    rw [hP]; linarith
  have hPLeFiveN : P ≤ 5 * n := by
    have e : 5 * (n : ℝ) * Real.log 2 = (n : ℝ) * (5 * Real.log 2) := by ring
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ 4 by linarith) hNNonneg
    rw [hP]; linarith
  have hMNNonneg : 0 ≤ (M : ℝ) * N := by positivity
  have hB : N * h * S * P ≤ 5 * (M * N * h * n ^ 2) := by
    have e1 : S * P ≤ (M * n) * (5 * n) := mul_le_mul hSM hPLeFiveN hP0 (by positivity)
    have e2 : N * h * (S * P) ≤ N * h * ((M * n) * (5 * n)) := mul_le_mul_of_nonneg_left e1 (by positivity)
    ring_nf at e2 ⊢; linarith
  have hTRpowFifthLeSixth : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hNegPowLeInvSTwentySeven : T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (s ^ 27)⁻¹ := by
    calc T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ ((20000 : ℝ)⁻¹ * (-27)) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = (s ^ 27)⁻¹ := by rw [Real.rpow_mul hTPos.le, ← hs, Real.rpow_neg hs0]; simp
  have hTRpowFifthNonneg : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg hTPos.le _
  have hTRpowSixthNonneg : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg hTPos.le _
  have hnz : (n : ℝ) * z ^ 2 ≤ 2 * s ^ 3 := by
    have : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hZPos.le hzs 2
    have := mul_le_mul hn2 this (by positivity) (by positivity)
    have e : 2 * s * s ^ 2 = 2 * s ^ 3 := by ring
    linarith
  have hNZSqNonneg : 0 ≤ (n : ℝ) * z ^ 2 := by positivity
  have h80 : 80 * s ^ 3 ≤ s ^ 27 := by
    have hHundredLeSPowTwentyFour : 100 ≤ s ^ 24 := le_trans hHundredLeS (le_self_pow₀ hs1 (by norm_num))
    have e : s ^ 27 = s ^ 3 * s ^ 24 := by ring
    have := mul_le_mul_of_nonneg_left hHundredLeSPowTwentyFour (pow_nonneg hs0 3)
    linarith [pow_nonneg hs0 3]
  have hDecayMulNZSqLeOne : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) ≤ 1 := by
    have hSPowTwentySevenPos : 0 < s ^ 27 := by positivity
    have a1 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤ 40 * (s ^ 27)⁻¹ := by linarith
    have a2 := mul_le_mul a1 hnz hNZSqNonneg (by positivity)
    have a3 : 40 * (s ^ 27)⁻¹ * (2 * s ^ 3) = 80 * s ^ 3 / s ^ 27 := by field_simp; ring
    have hScaledCubeRatioLeOne : 80 * s ^ 3 / s ^ 27 ≤ 1 := (div_le_one hSPowTwentySevenPos).2 h80
    linarith
  have hTenDivZLeFifteen : 10 / z ≤ 15 := by rw [div_le_iff₀ hZPos]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z :=
    ⟨_, rfl⟩
  have hA' : A ≤ 40 * ε * (n * z ^ 2) + 16 := by
    have : A = 40 * ε * (n * z ^ 2) + 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) + 10 / z := by
      rw [hA]; ring
    linarith
  have hK0 : 0 ≤ (M : ℝ) * N * h := by positivity
  have hKA : (M : ℝ) * N * h * A ≤ (M : ℝ) * N * h * (40 * ε * (n * z ^ 2) + 16) := mul_le_mul_of_nonneg_left hA' hK0
  have hHLeMNH : h ≤ (M : ℝ) * N * h := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM1 hN1) hHPos.le
    linarith
  have hExpandedDifference : (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
      (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) =
        N * D - N * h * S * z + h + N * h * S * P + (M : ℝ) * N * h * A := by
    rw [hP, hA]; ring
  constructor
  · rw [hExpandedDifference]
    have hPolynomialLeScaledCube : 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 ≤ 57 * s ^ 3 := by
      have : (n : ℝ) ^ 2 ≤ 4 * s ^ 2 := by
        have := pow_le_pow_left₀ hNNonneg hn2 2
        have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        linarith
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      have : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1
      linarith
    have hMN : (M : ℝ) * N ≤ s * s ^ 10 := mul_le_mul hMs hNLeSTenth (by linarith) hs0
    have hPolynomialNonneg : 0 ≤ 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 := by positivity
    have hMNPolynomialBound : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ (s * s ^ 10) * (57 * s ^ 3) :=
      mul_le_mul hMN hPolynomialLeScaledCube hPolynomialNonneg (by positivity)
    have hMNPolynomialLeHalfT : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ T / 2 := by
      have : (s * s ^ 10) * (57 * s ^ 3) = 57 * s ^ 14 := by ring
      linarith
    have hHMulBound := mul_le_mul_of_nonneg_left hMNPolynomialLeHalfT hHPos.le
    have hEpsMulLe2 : ε * (n * z ^ 2) ≤ 1 / 4 * (n * z ^ 2) := mul_le_mul_of_nonneg_right hε' hNZSqNonneg
    have hNHSZNonneg : 0 ≤ N * h * S * z := by positivity
    have hHTLeSqDivBillion : h * T ≤ (h * T) ^ 2 / 10 ^ 9 := by
      rw [le_div_iff₀ (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left (le_trans hBillionLeT (le_mul_of_one_le_left hTPos.le hOneLeH)) (by positivity)
    have hMNHEpsilonBound : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≤ (M : ℝ) * N * h * (1 / 4 * (n * z ^ 2)) :=
      mul_le_mul_of_nonneg_left hEpsMulLe2 hK0
    ring_nf at hNDLeHalfHT hNHSZNonneg hB hKA hMNHEpsilonBound hHLeMNH hHMulBound hHTLeSqDivBillion ⊢
    linarith
  · rw [hExpandedDifference]
    have hEpsilonPolynomialNonneg : 0 ≤ (n : ℝ) ^ 2 + ε * n * z ^ 2 + 1 := by positivity
    have hCK : 70 * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) ≤ C * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have hK1 : (M : ℝ) * N * h * (n ^ 2) ≥ 0 := by positivity
    have hK2 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≥ 0 := by positivity
    ring_nf at hTSixthLogHTSqLeH hB hKA hHLeMNH hCK hK1 hK2 hK0 ⊢
    linarith

end ZetaTheory.DefectVanishesOn.GridAssembly.ScaleBudget
