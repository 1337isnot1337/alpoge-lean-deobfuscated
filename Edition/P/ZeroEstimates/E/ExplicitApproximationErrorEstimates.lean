/- Reading edition
Absorbs additive errors into a square root and derives explicit scale estimates from the
lower bound Λ ≥ (G/e)²⁰.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem add_errors_le_sqrt_sq_add {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (hr1Le : r₁ ≤ r) (hr1Sqrt : r₁ ≤ Real.sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (hOneLeE4 : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have hOneLeNz : 1 ≤ N * z := by nlinarith
  have hsq : Real.sqrt (N * z) ≤ N * z := by
    calc Real.sqrt (N * z) ≤ Real.sqrt ((N * z) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N * z := Real.sqrt_sq (by linarith)
  have hr₁' : r₁ ≤ N * z := hr1Sqrt.trans hsq
  have hc0 : 0 ≤ 2 * e' + 63 * N * e := by positivity
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁ hr1Le 2
  have h2 : r₁ * (2 * e' + 63 * N * e) ≤ (N * z) * (2 * e' + 63 * N * e) :=
    mul_le_mul_of_nonneg_right hr₁' hc0
  have hZeNonneg : 0 ≤ z * e' := by positivity
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hOneLe13 : 1 ≤ N ^ 2 * z := by nlinarith
  have hA : N * (z * e') ≤ N ^ 2 * (z * e') := mul_le_mul_of_nonneg_right hNN hZeNonneg
  have hB1 : e' * e' ≤ 1 * e' := mul_le_mul_of_nonneg_right hOneLeE4 he'0
  have hEPrimeLe : 1 * e' ≤ (N ^ 2 * z) * e' := mul_le_mul_of_nonneg_right hOneLe13 he'0
  have hESqLe : e * e ≤ z * e := mul_le_mul_of_nonneg_right (by linarith) he.le
  have hC : N ^ 2 * (e * e) ≤ N ^ 2 * (z * e) := mul_le_mul_of_nonneg_left hESqLe (by positivity)
  have hD1 : (N * e') * e ≤ (N * e') * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hNeLe : N * e' ≤ (N ^ 2 * z) * e' := by
    have : N ≤ N ^ 2 * z := by nlinarith
    exact mul_le_mul_of_nonneg_right this he'0
  have hN2zEPrimeNonneg : 0 ≤ N ^ 2 * z * e' := by positivity
  have hN2zENonneg : 0 ≤ N ^ 2 * z * e := by positivity
  nlinarith

theorem log_scale_cost_le_lambda {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hTenNLeG : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) /
      (e / 4) ^ 3 ≤ Λ := by
  set S' := N * (G + 2) with hS'
  have hLower19 : 1 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hSPos : 0 < S' := by positivity
  have hSLe : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hNLeG (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by
    rw [le_div_iff₀ he]; nlinarith
  have hLogTermNonneg3 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have hLogBound28 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set I := N * G + 2000 * N * S' * Real.log (2 * S' / e) with hI
  have hI0 : 0 ≤ I := by positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hNLeG (by linarith)) (by positivity) (by norm_num)
      have hGGLeG5 : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hLower19 (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogBound28 (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hNLeG hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hpre : 8 * S' * N ^ 3 ≤ 16 * G ^ 5 := by
    have hN3LeG3 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hNPos7 hNLeG 3
    have : S' * N ^ 3 ≤ (2 * G ^ 2) * G ^ 3 := mul_le_mul hSLe hN3LeG3 (by positivity) (by positivity)
    nlinarith
  have hGPower : G ^ 20 ≤ Λ * e ^ 4 := by
    have hOneLeInvE : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 4 = G ^ 20 * (1 / e) ^ 16 := by field_simp
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 16 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInvE)
    have h3 : (G / e) ^ 20 * e ^ 4 ≤ Λ * e ^ 4 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hTenPowLe : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = (100 : ℝ) ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have hKeyLe : 16 * G ^ 5 * (16001 * G ^ 5) * 64 ≤ Λ * e ^ 4 := by
    have : 16 * G ^ 5 * (16001 * G ^ 5) * 64 = 16385024 * G ^ 10 := by ring
    have hG20Eq : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hProdLe : (8 * S' * N ^ 3 * I) * e ≤ 16 * G ^ 5 * (16001 * G ^ 5) := by
    have := mul_le_mul hpre hinner (by positivity) (by positivity)
    calc (8 * S' * N ^ 3 * I) * e = 8 * S' * N ^ 3 * (e * I) := by ring
      _ ≤ _ := this
  have hfin : (8 * S' * N ^ 3 * I) * e ≤ (Λ * (e / 4) ^ 3) * e := by
    have : (Λ * (e / 4) ^ 3) * e = Λ * e ^ 4 / 64 := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right hfin he

theorem normalized_error_le_one_tenth {G e N Λ B : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hTenNLeG : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) :
    (B + (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) +
        2000 * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set I := N * G + 2000 * N * M * Real.log (2 * M / e) with hI
  set W := 2000 * T * (2 * T / (e / 64)) with hW
  have he0 : e ≠ 0 := he.ne'
  have hLower19 : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := mul_le_mul hN (show (1 : ℝ) ≤ G + 2 by linarith) zero_le_one hNPos7
    linarith
  have hTwoGLeGSq : 2 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ G by linarith) hGNonneg
    linarith
  have hMLe : M ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hNLeG (by linarith)
    linarith
  have hTPos : 0 < T := by linarith
  have hTLe : T ≤ 5 * G ^ 2 := by linarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have hLogTermNonneg3 : 0 ≤ Real.log (2 * M / e) := Real.log_nonneg hq
  have hLogBound28 : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have hIe : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have hNGLe : N * G ≤ G * G := mul_le_mul_of_nonneg_right hNLeG hGNonneg
      have hG2G5 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hLower19 (by norm_num)
      have : e * (N * G) ≤ 1 * (N * G) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hNPos7 hGNonneg)
      linarith
    have h2 : e * (2000 * N * M * Real.log (2 * M / e)) ≤ 4000 * N * M ^ 2 := by
      have hk : 0 ≤ 2000 * N * M := mul_nonneg (mul_nonneg (by norm_num) hNPos7) (by linarith)
      have : e * (2000 * N * M * Real.log (2 * M / e)) ≤ e * (2000 * N * M * (2 * M / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogBound28 hk) he.le
      have heq : e * (2000 * N * M * (2 * M / e)) = 4000 * N * M ^ 2 := by
        field_simp <;> ring
      linarith
    have h3 : 4000 * N * M ^ 2 ≤ 16000 * G ^ 5 := by
      have hM2 : M ^ 2 ≤ (2 * G ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hMLe 2
      have hMSqLe : M ^ 2 ≤ 4 * G ^ 4 := by linarith
      have : N * M ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hNLeG hMSqLe (by positivity) hGNonneg
      linarith
    have hsplit : e * I = e * (N * G) + e * (2000 * N * M * Real.log (2 * M / e)) := by
      rw [hI]; ring
    linarith
  have hEWEq : e * W = 256000 * T ^ 2 := by
    rw [hW]; field_simp <;> ring
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt hLambdaPos.le
  have hBs : B ≤ s := (le_abs_self B).trans (Real.abs_le_sqrt hB)
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have hGPower : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by
      field_simp
    have hE10LeE2 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := hGPower
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right hE10LeE2 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hEsNonneg : 0 ≤ e * s := mul_nonneg he.le hs0
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by
      have h := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) he.le
      linarith
    exact mul_le_mul_of_nonneg_right this hs0
  have hG10LeEs : G ^ 10 ≤ e * s := hY.trans hXY
  have hP : e * B + e * I + e * W ≤ e * s + 6416001 * G ^ 5 := by
    have h1 : e * B ≤ e * s := mul_le_mul_of_nonneg_left hBs he.le
    have hTSqLe : T ^ 2 ≤ (5 * G ^ 2) ^ 2 := pow_le_pow_left₀ hTPos.le hTLe 2
    have hG4LeG5 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ hLower19 (by norm_num)
    linarith
  have hG5Nonneg : 0 ≤ G ^ 5 := pow_nonneg hGNonneg 5
  have hMulTLe : (e * B + e * I + e * W) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * T) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have hMulTBound : (e * s + 6416001 * G ^ 5) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hG8Ge : (51200 : ℝ) ≤ G ^ 8 :=
    calc (51200 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hG13Ge : (328499251200 : ℝ) ≤ G ^ 13 :=
    calc (328499251200 : ℝ) ≤ 100 ^ 13 := by norm_num
      _ ≤ G ^ 13 := pow_le_pow_left₀ (by norm_num) hG 13
  have hMulG8Le : 51200 * (G ^ 2 * (e * s)) ≤ G ^ 8 * (G ^ 2 * (e * s)) :=
    mul_le_mul_of_nonneg_right hG8Ge (mul_nonneg (sq_nonneg G) hEsNonneg)
  have hMulG13Le : 328499251200 * G ^ 7 ≤ G ^ 13 * G ^ 7 := mul_le_mul_of_nonneg_right hG13Ge (pow_nonneg hGNonneg 7)
  have hG20LeMul : G ^ 10 * G ^ 10 ≤ G ^ 10 * (e * s) := mul_le_mul_of_nonneg_left hG10LeEs (pow_nonneg hGNonneg 10)
  have key : e * ((B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) :=
    calc e * ((B + I + W) * (5120 * T)) = (e * B + e * I + e * W) * (5120 * T) := by ring
      _ ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) := hMulTLe.trans hMulTBound
      _ ≤ (e * s) * G ^ 10 := by linarith
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY hEsNonneg
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have hSumMulLe : (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) hLambdaPos
  rw [div_le_iff₀ hD]
  have hRewriteEq : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by
    field_simp <;> ring
  rw [hRewriteEq, le_div_iff₀ (by linarith)]
  exact hSumMulLe

end ZeroEstimates
