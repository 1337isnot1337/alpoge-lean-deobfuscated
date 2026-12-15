/- Reading edition
Collects explicit real inequalities between size, degree, count and threshold parameters
under polynomial separation hypotheses, bounding accumulated error terms by k·N·β/S⁴ and a
logarithmic budget by a power of S.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ZetaTheory.MultiModulusAssembly.DegreeParameterBounds

theorem scale_and_log_error_bounds (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (hzNonneg3 : 0 ≤ z) (hzLeS : z ≤ S) (hOneLeK12 : 1 ≤ k)
    (hkLeS3 : k ≤ S) (hN : S ^ 20 ≤ N) (hNLeT : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (htNonneg4 : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hSNeZero : S ≠ 0 := hS0.ne'
  have hSLePowTwenty : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have hNPos : 0 < N := by linarith
  have hNNeZero : N ≠ 0 := hNPos.ne'
  have hHundredLeN : 100 ≤ N := by linarith
  have hOneLeT : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have hTPos : 0 < T := by linarith
  have hTLePowThirty : T ≤ T ^ 30 := le_self_pow₀ hOneLeT (by norm_num)
  have hBetaPos : 0 < β := by linarith
  have hNPowTenLeBeta : N ^ 10 ≤ β := by linarith
  have hSixteenLeSPowTen : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hSqrtSplit : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul hNPos.le]
    rw [hSqrtSplit]
    have hPowLeSqrtN : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have hSqrtSq2 : √N ^ 2 = N := Real.sq_sqrt hNPos.le
    have hSqrtKZLe : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul hkLeS3 hzLeS hzNonneg3 hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have hSqrtKZSuccLe : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul hkLeS3 (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set sqrtN := √N with hsN
    set sk := √(k * z) with hsk
    set skSucc := √(k * (z + 1)) with hSkSuccDef
    have hSkNonneg : 0 ≤ sk := Real.sqrt_nonneg _
    have hSkSuccNonneg : 0 ≤ skSucc := Real.sqrt_nonneg _
    have hOneLeScale : 1 ≤ sqrtN := le_trans (one_le_pow₀ hS1) hPowLeSqrtN
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right hzLeS hBetaPos.le
      linarith
    have hTSkLe : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS hSqrtKZLe hSkNonneg (by positivity)
      linarith
    have hTenTSkNonneg : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have hXNonneg : 0 ≤ X := by positivity
    have hInvSPowSevenLeOne : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have hInvPowNonneg3 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have hScaledQuotientLeX : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have hHundredLeKS : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right hOneLeK12 hS0.le
        linarith
      have hProdNonneg22 : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left hHundredLeKS hProdNonneg22
      have hb := mul_le_mul_of_nonneg_left hc hProdNonneg22
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hHundredLeSPow : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have hSPowSplit : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left hHundredLeSPow (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := hScaledQuotientLeX 20 (by norm_num)
    have h3 : (sqrtN * (skSucc + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have hScaledInvProductLeOne : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact hSixteenLeSPowTen
      have hc : sqrtN * (skSucc + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * sqrtN := by
        have ha : sqrtN * (skSucc + (S ^ 7)⁻¹) ≤ sqrtN * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hLeMulS : sqrtN ≤ S * sqrtN := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have hFourHundredSPowLeKScale : 400 * S ^ 7 ≤ k * sqrtN := by
        have hFourHundredLeSCube : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right hFourHundredLeSCube (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right hOneLeK12 (by linarith : (0 : ℝ) ≤ sqrtN)
        linarith
      calc (sqrtN * (skSucc + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * sqrtN) * (20 * S ^ 2 * β) := mul_le_mul hc hρ hTenTSkNonneg (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← hSqrtSq2]
          have hb : 0 ≤ sqrtN * β := by positivity
          have := mul_le_mul_of_nonneg_right hFourHundredSPowLeKScale hb
          linarith
    have h4 : (sqrtN * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (sqrtN * sk)) ≤ X := by
      have hA : 1 ≤ sqrtN * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : sqrtN * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (sqrtN * (S ^ 7)⁻¹) := by linarith
      have hd : t * (sqrtN * sk) ≤ sqrtN * (2 * S ^ 2 * β) := by
        rw [show t * (sqrtN * sk) = sqrtN * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left hTSkLe (by linarith)
      calc (sqrtN * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (sqrtN * sk))
          ≤ (2 * (sqrtN * (S ^ 7)⁻¹)) * (sqrtN * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← hSqrtSq2]; field_simp; try ring
        _ ≤ X := hScaledQuotientLeX 4 (by norm_num)
    have hQuotientEqFiveX : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [hQuotientEqFiveX]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have hSPowEqYSqMul : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, hSPowEqYSqMul]
    have hLogProductLeSelf : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have hNCubeLower : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hHundredLeN 3
      norm_num at this
      linarith
    have hNPowSevenLeTen : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hScaledNPowFourLeBeta : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right hNCubeLower (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have hYAddTwoSqLe : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have hOneLeSPowThirteen : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have hYLeKYSqSPow : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) hOneLeSPowThirteen
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) hOneLeK12
      linarith [hyy']
    have hYSqSPowLeKYSqSPow : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) hOneLeK12
      linarith
    have hProdNonneg22 : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left hYAddTwoSqLe (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left hYLeKYSqSPow hProdNonneg22
          have h2 := mul_le_mul_of_nonneg_left hYSqSPowLeKYSqSPow hProdNonneg22
          linarith

end ZetaTheory.MultiModulusAssembly.DegreeParameterBounds
