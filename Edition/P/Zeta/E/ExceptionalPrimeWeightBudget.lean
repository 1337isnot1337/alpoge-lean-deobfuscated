/- Reading edition
Combines bounds on the initial exceptional weight and two transfer costs to show their
total is strictly less than one.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ExceptionalPrimeWeightBounds

theorem total_exceptional_weight_lt_one {o T G σ' k degree2 NF S K Λ degreeSum3 shiftComplexityBound errorTerm14 sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (hTLeG : T ≤ G) (hσ : 1 ≤ σ') (hCardNe2 : 0 ≤ k) (hKBound15 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (hRadiusNonneg : 0 ≤ degree2) (hRadiusLe7 : degree2 ≤ T * G ^ 7) (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = degree2 + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * degree2 + 1))
    (hSumDNonneg : 0 ≤ degreeSum3) (hSumDUpper : degreeSum3 ≤ k * (σ' * G ^ 20))
    (hTotalDef2 : shiftComplexityBound = 2 * degree2 * (degreeSum3 + 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2))))
    (hfH : errorTerm14 = degreeSum3 + degree2 ^ 2 * T ^ 2 + 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (hShLe : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + shiftComplexityBound / (K * Λ) + (errorTerm14 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have hTPos : 0 < T := by linarith
  have hGPos2 : 0 < G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hSigmaPos : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with hPDef4
  have hTLeP : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have hGPowMono : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ hOneLeG h
  have hGPowPos : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos hGPos2 a
  have hGPowLeSigmaMul : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (hGPowPos a).le hσ
  have hKLeG : k ≤ G := hKBound15.trans hTLeG
  have hOneLeGEighth : 1 ≤ G ^ 8 := one_le_pow₀ hOneLeG
  have hRadiusLeGEight : degree2 ≤ G ^ 8 := by
    calc degree2 ≤ T * G ^ 7 := hRadiusLe7
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right hTLeG (hGPowPos 7).le
      _ = G ^ 8 := by ring
  have hNFUpper : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left hTLeG hSigmaPos.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right hSigmaPos.le hOneLeG
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ hOneLeG
    have hSigmaMulTAddBound : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul hKLeG hSigmaMulTAddBound (by positivity) hGPos2.le
      _ = 6 * σ' * G ^ 2 := by ring
  have hSUpper : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := hGPowMono 2 8 (by norm_num)
    have h2 := hGPowMono 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 hSigmaPos.le
    have h5 := hGPowLeSigmaMul 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (hGPowPos 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * degree2 + 1 with hDenDef
  have hDenPos : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := hGPowLeSigmaMul 8
    linarith
  have hSumDLeSigmaGPow : degreeSum3 ≤ σ' * G ^ 21 := by
    calc degreeSum3 ≤ k * (σ' * G ^ 20) := hSumDUpper
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right hKLeG (by positivity)
      _ = σ' * G ^ 21 := by ring
  have hLogTwiceRadiusUpper : Real.log (2 * degree2) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos.le hTLeG 2
  have hL : T ^ 2 + Real.log (2 * degree2) ≤ 3 * G ^ 8 := by
    have := hGPowMono 2 8 (by norm_num)
    linarith
  have hRadiusSqLeGSixteenth : degree2 ^ 2 ≤ G ^ 16 := by
    calc degree2 ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hRadiusNonneg hRadiusLeGEight 2
      _ = G ^ 16 := by ring
  have hW : 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2)) ≤ 6000 * G ^ 24 := by
    calc 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2)) ≤ 2000 * degree2 ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRadiusSqLeGSixteenth (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have hSigmaGPowMono : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (hGPowMono 21 24 (by norm_num)) hSigmaPos.le
  have hGTwentyFourLeSigmaMul := hGPowLeSigmaMul 24
  have hTotalBound5 : shiftComplexityBound ≤ 12002 * σ' * G ^ 32 := by
    rw [hTotalDef2]
    have hY : degreeSum3 + 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * degree2 * (degreeSum3 + 2000 * degree2 ^ 2 * (T ^ 2 + Real.log (2 * degree2))) ≤ 2 * degree2 * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have hFHeightBound : errorTerm14 ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : degree2 ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul hRadiusSqLeGSixteenth hTSqLeGSq (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := hGPowMono 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := hGTwentyFourLeSigmaMul
    linarith
  have hSProductEq : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have hSSqBound : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) hSUpper 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have hSSqMulPBound : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with hZDef3
  have hZNonneg : 0 ≤ Z := by positivity
  have hSigmaLeSq : σ' ≤ σ' ^ 2 := by nlinarith
  have hSigmaMulGThirtyTwoLeZ : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right hSigmaLeSq (hGPowPos 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have hSigmaMulGPowLe : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (hGPowMono 24 32 (by norm_num)) hSigmaPos.le
  have hGTwentyLeSigmaMul : G ^ 20 ≤ σ' * G ^ 32 := (hGPowMono 20 32 (by norm_num)).trans (hGPowLeSigmaMul 32)
  have hSigmaSqMulGPowMulPLeZ : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGPowMono 16 32 (by norm_num)) (by positivity)) hP0.le
  have hTotalLeScaledZ : shiftComplexityBound + (errorTerm14 + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [hSProductEq]
    linarith
  have hProductLeLambda : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ hOneLeG) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := hGPowMono _ _ (by omega)
    have hScaledPCubeLeTPow : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [hPDef4, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have hTenPowLeTSeventy : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right hTenPowLeTSeventy (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) hScaledPCubeLeTPow (by positivity) (by positivity)
      _ ≤ Λ := h1
  have hCubeProductNonneg : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hProductLeLambda
  have hRatioSumLeHundredth : shiftComplexityBound / (K * Λ) + (errorTerm14 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have hKMulLambdaEq : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [hKMulLambdaEq, div_div_eq_mul_div, div_le_iff₀ hLambdaPos]
    calc (shiftComplexityBound + (errorTerm14 + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right hTotalLeScaledZ (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [hZDef3]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have hShLeFiftieth : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ hLambdaPos]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hTPos.le hTLeP 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ hOneLeG))
      linarith
    linarith
  linarith

end ZetaTheory.IsAdmissibleZeta.ExceptionalPrimeWeightBounds
