/- Reading edition
Bounds a polynomial and logarithmic error term divided by a dominant scale parameter by
the inverse ninth power of the base scale under explicit power-hierarchy inequalities.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem error_div_lambda_le_inv_S_pow {S G L l B Q Λ k R : ℝ} (hS : 100 ≤ S) (hSPowLeG2 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (hLPowLe2 : L ^ 40 ≤ S) (hL : 2 ≤ L) (hOneLe29 : 1 ≤ k) (hkLeLSq : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (hOneLeL3 : 1 ≤ l) (hLPowLeG : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (hLogQBound6 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) :
    (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans hSPowLeG2
  have hHundredLeG : 100 ≤ G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hOneLeL : 1 ≤ L := by linarith
  have hLLeG : L ≤ G := ((le_self_pow₀ hOneLeL (by norm_num)).trans hLPowLe2).trans hSLeG2
  have hSmallLLeG : l ≤ G := (le_self_pow₀ hOneLeL3 (by norm_num)).trans hLPowLeG
  have hKNonneg : 0 ≤ k := by linarith
  have hRNonneg : 0 ≤ R := by linarith
  have hSmallLNonneg : 0 ≤ l := by linarith
  have hGSqEqMul : G ^ 2 = G * G := by ring
  have hKLeGSq : k ≤ G ^ 2 := hkLeLSq.trans (pow_le_pow_left₀ (by linarith) hLLeG 2)
  have hSmallLMulLSqLeGCube : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) hLLeG 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul hSmallLLeG h1 (by positivity) hGNonneg
      _ = G ^ 3 := by ring
  have hOneLeGCube : 1 ≤ G ^ 3 := one_le_pow₀ hOneLeG
  have hTenThousandLeGSq : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul hHundredLeG hHundredLeG (by norm_num) hGNonneg
    linarith
  have hRLeGFifth : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hTenThousandLeGSq (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg hKNonneg hRNonneg; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul hKLeGSq hRLeGFifth hRNonneg (by positivity)
        _ = G ^ 7 := by ring
    have hGEighthEqMul : G ^ 8 = G * G ^ 7 := by ring
    have hOneLeGSeventh : 1 ≤ G ^ 7 := one_le_pow₀ hOneLeG
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [hGEighthEqMul]; linarith
  have hKSuccLeGCube : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ hOneLeG
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have hSmallLBLeGSq : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB hSmallLNonneg
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul hLPowLeG hSLeG2 (by linarith) hGNonneg
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left hSmallLBLeGSq hKNonneg
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right hKLeGSq (by positivity)
      _ = G ^ 4 := by ring
  have hLogProductLeGEleven : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have hKMulLeGTenth : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul hKLeGSq hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) hKMulLeGTenth (by positivity) hGNonneg
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have hLogQLeG : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hLogKLeGSq : Real.log k ≤ G ^ 2 := (Real.log_le_self hKNonneg).trans hKLeGSq
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have hGLeGEleventh : G ≤ G ^ 11 := le_self_pow₀ hOneLeG (by norm_num)
    have hGSqLeGEleventh : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have hTotalLeGPow : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have hGTwentyNineEqMul : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [hGTwentyNineEqMul]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left hTotalLeGPow (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hSNinePos : 0 < S ^ 9 := by positivity
  have hfin : 8000 * G ^ 56 * S ^ 9 ≤ Λ := by
    have hSNinthLeGNinth : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) hSLeG2 9
    have hEightThousandLeGSq : 8000 ≤ G ^ 2 := by linarith
    calc 8000 * G ^ 56 * S ^ 9 ≤ G ^ 2 * G ^ 56 * G ^ 9 := by gcongr
      _ = G ^ 67 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hOneLeG (by norm_num)
      _ ≤ Λ := hΛ
  rw [← mul_div_assoc, div_le_iff₀ hLambdaPos, inv_mul_eq_div, le_div_iff₀ hSNinePos]
  calc _ ≤ 8000 * G ^ 56 * S ^ 9 := mul_le_mul_of_nonneg_right hN hSNinePos.le
    _ ≤ Λ := hfin

end ZeroEstimates
