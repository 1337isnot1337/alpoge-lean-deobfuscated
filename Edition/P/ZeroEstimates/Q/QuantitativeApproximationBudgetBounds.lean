/- Reading edition
Combines growth and logarithmic estimates to bound a cubic error denominator expression by
Λ and a normalized approximation error by one tenth.
-/

module
public import P.ZeroEstimates.E.ExplicitApproximationErrorEstimates

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ApproximationBudgetBounds

theorem height_bound_or_degenerate {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hTenNLeG : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2) with hM
  have hLower19 : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hMLe13 : M ≤ 2 * G ^ 2 := by nlinarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have hLogRatioLeRatio : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have h1 : e * (N * G) ≤ G ^ 2 := by nlinarith
  have hk : 0 ≤ c * N * M := by positivity
  have h2 : e * (c * N * M * Real.log (2 * M / e)) ≤ 2 * c * N * M ^ 2 := by
    have : e * (c * N * M * Real.log (2 * M / e)) ≤ e * (c * N * M * (2 * M / e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogRatioLeRatio hk) he.le
    have heq : e * (c * N * M * (2 * M / e)) = 2 * c * N * M ^ 2 := by field_simp
    linarith
  have hM2 : M ^ 2 ≤ 4 * G ^ 4 := by nlinarith
  have hCNLeGMulSelf : c * N ≤ G * G := mul_le_mul hc hNLeG hNPos7 hGNonneg
  have h3 : 2 * c * N * M ^ 2 ≤ 8 * G ^ 6 := by
    have := mul_le_mul hCNLeGMulSelf hM2 (sq_nonneg M) (by positivity)
    nlinarith
  have hNineGPowSixLeSeven : 9 * G ^ 6 ≤ G ^ 7 := by
    have : 9 * G ^ 6 ≤ G * G ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show G * G ^ 6 = G ^ 7 by ring]
  have hGSqLeSix : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ hLower19 (by norm_num)
  have hsplit : e * (N * G + c * N * M * Real.log (2 * M / e)) =
      e * (N * G) + e * (c * N * M * Real.log (2 * M / e)) := by ring
  rw [hsplit]
  linarith

theorem scaled_cubic_error_le {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hTenNLeG : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hdNonneg : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  set M := N * (G + 2) with hM
  have hLower19 : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hMLe13 : M ≤ 2 * G ^ 2 := by nlinarith
  have hMNonneg17 : 0 ≤ M := by positivity
  have hN3LeG3 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hNPos7 hNLeG 3
  have hDMLeGTwiceGSq : d * M ≤ G * (2 * G ^ 2) := mul_le_mul hd hMLe13 hMNonneg17 hGNonneg
  have hDMNCubeLe : d * M * N ^ 3 ≤ 2 * G ^ 6 := by
    have := mul_le_mul hDMLeGTwiceGSq hN3LeG3 (by positivity) (by positivity)
    nlinarith
  have hL : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) = 512 * (d * M * N ^ 3) * (e * I) := by
    field_simp; ring
  have hR : 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := by
    have h0 : 0 ≤ e * I := mul_nonneg he.le hI0
    have := mul_le_mul hDMNCubeLe hI h0 (by positivity)
    nlinarith
  have hScaledGPowThirteenLeTwenty : 1024 * G ^ 13 ≤ G ^ 20 := by
    have h7 : (1024 : ℝ) ≤ G ^ 7 :=
      calc (1024 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
    have := mul_le_mul_of_nonneg_right h7 (pow_nonneg hGNonneg 13)
    nlinarith [show G ^ 7 * G ^ 13 = G ^ 20 by ring]
  have hEPowSixteenLeOne : e ^ 16 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hGPower : e ^ 4 * (G / e) ^ 20 = G ^ 20 / e ^ 16 := by field_simp
  have hGPowLeDivEPowSixteen : G ^ 20 ≤ G ^ 20 / e ^ 16 := by
    rw [le_div_iff₀ (pow_pos he 16)]
    exact mul_le_of_le_one_right (pow_nonneg hGNonneg 20) hEPowSixteenLeOne
  have hEPowFourPos : 0 < e ^ 4 := pow_pos he 4
  have key : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) ≤ e ^ 4 * Λ := by
    rw [hL]
    calc 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := hR
      _ = 1024 * G ^ 13 := by ring
      _ ≤ G ^ 20 := hScaledGPowThirteenLeTwenty
      _ ≤ G ^ 20 / e ^ 16 := hGPowLeDivEPowSixteen
      _ = e ^ 4 * (G / e) ^ 20 := hGPower.symm
      _ ≤ e ^ 4 * Λ := mul_le_mul_of_nonneg_left hΛ hEPowFourPos.le
  exact le_of_mul_le_mul_left key hEPowFourPos

theorem normalized_error_le_one_tenth2 {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hTenNLeG : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (hdNonneg : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set W := c * T * (2 * T / (e / 64)) with hW
  have hLower19 : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hMLe13 : M ≤ 2 * G ^ 2 := by nlinarith
  have hMNonneg17 : 0 ≤ M := by positivity
  have hTPos : 0 < T := by linarith
  have hTLeFiveGSq : T ≤ 5 * G ^ 2 := by nlinarith
  have hEMulWEq : e * W = 128 * c * T ^ 2 := by rw [hW]; field_simp; ring
  have hTSqLeTwentyFiveGPowFour : T ^ 2 ≤ 25 * G ^ 4 := by nlinarith
  have hCTSqBound : c * T ^ 2 ≤ G * (25 * G ^ 4) := mul_le_mul hc hTSqLeTwentyFiveGPowFour (sq_nonneg T) hGNonneg
  have hGFifthScaledLe : 3200 * G ^ 5 ≤ G ^ 7 := by
    have hGSqLower : (3200 : ℝ) ≤ G ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hGSqLower (pow_nonneg hGNonneg 5)
    nlinarith [show G ^ 2 * G ^ 5 = G ^ 7 by ring]
  have hEWLeGPowSeven : e * W ≤ G ^ 7 := by nlinarith
  have hEWNonneg : 0 ≤ e * W := by rw [hEMulWEq]; positivity
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt hLambdaPos.le
  have hBs : |B| ≤ s := Real.abs_le_sqrt hB
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have hGPower : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by field_simp
    have hE10LeE2 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := hGPower
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right hE10LeE2 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by nlinarith
    exact mul_le_mul_of_nonneg_right this hs0
  have hGPowTenLeES : G ^ 10 ≤ e * s := hY.trans hXY
  have hESNonneg : 0 ≤ e * s := mul_nonneg he.le hs0
  have hEBLeES : e * B ≤ e * s := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hBs) he.le
  have hBg : -(e * s) ≤ e * B := by
    have h : -s ≤ B := by linarith [neg_abs_le B]
    calc -(e * s) = e * (-s) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left h he.le
  have hEINonneg : 0 ≤ e * I := mul_nonneg he.le hI0
  have hP : e * B + e * I + e * W ≤ e * s + 2 * G ^ 7 := by linarith only [hEBLeES, hI, hEWLeGPowSeven]
  have hDScaledTLeScaledGCube : d * (5120 * T) ≤ 25600 * G ^ 3 := by
    have h := mul_le_mul hd (show 5120 * T ≤ 5120 * (5 * G ^ 2) by linarith) (by linarith) hGNonneg
    exact h.trans (le_of_eq (by ring))
  have hDScaledTNonneg : 0 ≤ d * (5120 * T) := by positivity
  have hGPowSevenLower : (102400 : ℝ) ≤ G ^ 7 :=
    calc (102400 : ℝ) ≤ 100 ^ 7 := by norm_num
      _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
  have hOneLeGCube : 1 ≤ G ^ 3 := one_le_pow₀ hLower19
  have hScaledGCubeLeGPowTen : 102400 * G ^ 3 ≤ G ^ 10 := by
    have := mul_le_mul_of_nonneg_right hGPowSevenLower (pow_nonneg hGNonneg 3)
    linarith only [this, show G ^ 7 * G ^ 3 = G ^ 10 by ring]
  have hESLower : (102400 : ℝ) ≤ e * s := by linarith only [hScaledGCubeLeGPowTen, hOneLeGCube, hGPowTenLeES]
  have hfin : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) ≤ (e * s) * G ^ 10 := by
    have a1 : (e * s) * (51200 * G ^ 3) ≤ (e * s) * (G ^ 10 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hScaledGCubeLeGPowTen]) hESNonneg
    have a2 : 51200 * G ^ 10 ≤ (e * s) / 2 * G ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [hESLower]) (by positivity)
    have a3 : (e * s) * (25600 * G ^ 3) ≤ (e * s) * (51200 * G ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [hOneLeGCube]) hESNonneg
    have e1 : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) = (e * s) * (25600 * G ^ 3) + 51200 * G ^ 10 := by ring
    have e2 : (e * s) * (G ^ 10 / 2) + (e * s) / 2 * G ^ 10 = (e * s) * G ^ 10 := by ring
    rw [e1]
    linarith only [a1, a2, a3, e2]
  have key : e * (d * (B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) := by
    calc e * (d * (B + I + W) * (5120 * T)) = (d * (5120 * T)) * (e * B + e * I + e * W) := by ring
      _ ≤ (d * (5120 * T)) * (e * s + 2 * G ^ 7) := mul_le_mul_of_nonneg_left hP hDScaledTNonneg
      _ ≤ (25600 * G ^ 3) * (e * s + 2 * G ^ 7) :=
          mul_le_mul_of_nonneg_right hDScaledTLeScaledGCube (by positivity)
      _ ≤ (e * s) * G ^ 10 := hfin
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY hESNonneg
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have hScaledSumLeESqLambda : d * (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) hLambdaPos
  rw [div_le_iff₀ hD]
  have hTenthScaledLambdaEq : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by field_simp; ring
  rw [hTenthScaledLambdaEq, le_div_iff₀ (by linarith)]
  linarith [hScaledSumLeESqLambda]

end ZeroEstimates.Field.Quantitative2.ApproximationBudgetBounds
