/- Reading edition
Combines bounds on the growth parameter, residue count, and step sizes to show an explicit
ratio built from them stays strictly below one.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ZeroEstimates.Field.Quantitative2.VanishingGram

theorem parameter_ratio_lt_one {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (hTCubedLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (hRLe15 : R' ≤ 10 * T ^ 2 / e) (hNPos7 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (hPowDvdPow : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have hTPos : 0 < T := by linarith
  have hGPos : 0 < G := by linarith
  have hEMulTLeOne : e * T ≤ 1 := by rwa [le_div_iff₀ hTPos] at he1
  set Q := G / e with hQEq5
  have hGLeQ : G ≤ Q := by rw [hQEq5, le_div_iff₀ he]; nlinarith
  have hTSqLeQ : T * T ≤ Q := by
    rw [hQEq5, le_div_iff₀ he]; nlinarith
  have hTenThousandLeQ : 10 ^ 4 ≤ Q := by nlinarith
  have hOneLeQ : 1 ≤ Q := by linarith
  have hQPos : 0 < Q := by linarith
  have hTLeQ : T ≤ Q := by nlinarith
  have hOneLeEMulQ : 1 ≤ e * Q := by rw [hQEq5, mul_div_cancel₀ _ he.ne']; linarith
  have hRLeTenQSq : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have hSLeThirteenQSq : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have hScaledSSqBound : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have hSMulNonneg : 0 ≤ S * (2 * S / e) := by positivity
  have hQLeQPowFive : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ hOneLeQ (by norm_num)
  have hQSqLeFifth : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hOneLeQ (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have hCMulNSuccBound : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hCScaledSSqBound : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) hScaledSSqBound hSMulNonneg (by linarith)
    have hQMulFifthEq : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have hQMulSuccEq : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have hQSqLeSixth : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ hOneLeQ (by norm_num)
    have hQLeQPowSix : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ hOneLeQ (by norm_num)
    linarith
  have hTotalNonneg : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner hTotalNonneg hQPos.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have hQPowTwentyLeLambda : Q ^ 20 ≤ Λ := hΛ
    have hKLower : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ hOneLeEMulQ
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), hSLeThirteenQSq]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul hKLower hQPowTwentyLeLambda (by positivity) hK0.le
  have hQPowDivPos : 0 < Q ^ 16 / 104 := by positivity
  have hScaledRatioBound : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum hQPowDivPos hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ hQPowDivPos]
    have hTenPowLeQNinth : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) hTenThousandLeQ 9
    have hQPowSplit : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [hQPowSplit]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) hTenPowLeQNinth
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end ZeroEstimates.Field.Quantitative2.VanishingGram
