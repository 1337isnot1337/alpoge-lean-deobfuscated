/- Reading edition
Under `10 ^ 4 ≤ Θ`, `100 ≤ T`, `10 ^ 8 ≤ K`, `Θ ^ K ≤ T ^ (1 / 10 ^ 5 : ℝ)`, `(N₃ : ℝ) ≤ 2 * (Θ ^
2100) ^ 300`, and `(N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700`, `power_budget_estimates` shows `(N₄ : ℝ) ≤ T ^
(1 / 2000 : ℝ)`. Two error combinations are also at most `T ^ (-(3 / 5 : ℝ))`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize.PowerBudget

theorem power_budget_estimates {Θ T : ℝ} {K N₃ N₄ : ℕ} (hΘ : 10 ^ 4 ≤ Θ) (hT : 100 ≤ T) (hK : 10 ^ 8 ≤ K)
    (hThetaPowLe20 : Θ ^ K ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN₃ : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300)
    (hNFour : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700) :
    (N₄ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
    Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 5 : ℝ)) ∧
    (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
        (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
      T ^ (-(3 / 5 : ℝ)) := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hSixLeTheta : (6 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hThetaNonneg : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hK' : (100000000 : ℕ) ≤ K := le_trans (by norm_num) hK
  have hThetaPowMulLe : ∀ n : ℕ, Θ ^ (K * n) ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ n := fun n => by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hThetaNonneg _) hThetaPowLe20 n
  have hTPowEqFifty : T ^ (1 / 2000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    norm_num
  have hTPowEqFiveThousand : T ^ (1 / 20 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (5000 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    norm_num
  have hX : Θ ^ 1260301 ≤ T ^ (1 / 20 : ℝ) := by
    rw [hTPowEqFiveThousand]
    exact le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) (hThetaPowMulLe 5000)
  have ha0 : (0 : ℝ) ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hTNegNineTenthsNonneg : (0 : ℝ) ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hba : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(13 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hca : T ^ (-(3 / 5 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := by
    rw [← Real.rpow_add hTPos]
    congr 1
    norm_num
  have hOneLeThetaPow : (1 : ℝ) ≤ Θ ^ 300 := one_le_pow₀ hOneLeTheta
  have hmid : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
      2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hba (pow_nonneg hThetaNonneg 300)]
  refine ⟨?_, ?_, ?_⟩
  · calc (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := hNFour
      _ ≤ Θ * Θ ^ 1470000 := by nlinarith [pow_nonneg hThetaNonneg 1470000]
      _ = Θ ^ 1470001 := by ring
      _ ≤ Θ ^ (K * 50) := pow_le_pow_right₀ hOneLeTheta (by omega)
      _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := hThetaPowMulLe 50
      _ = T ^ (1 / 2000 : ℝ) := hTPowEqFifty.symm
  · have h2 : 2 * Θ ^ 300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ (le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num : 301 ≤ 1260301)) hX)
      nlinarith [pow_nonneg hThetaNonneg 300]
    calc Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
          2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := hmid
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right h2 ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm
  · have hN : (N₃ : ℝ) * N₄ ≤ (2 * Θ ^ 1050000) ^ 2 := by
      calc (N₃ : ℝ) * N₄ ≤ (2 * (Θ ^ 2100) ^ 300) * (2 * (Θ ^ 2100) ^ 700) :=
            mul_le_mul hN₃ hNFour (Nat.cast_nonneg _) (by positivity)
        _ = (2 * Θ ^ 1050000) ^ 2 := by ring
    have hs : Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1050000 := by
      calc Real.sqrt (N₃ * N₄) ≤ Real.sqrt ((2 * Θ ^ 1050000) ^ 2) := Real.sqrt_le_sqrt hN
        _ = 2 * Θ ^ 1050000 := Real.sqrt_sq (by positivity)
    have hThetaWeightedSumLe : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤
        3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hOneLeThetaPow ha0]
    have hfst : (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1260000 := by
      calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ (Θ ^ 2100) ^ 100 * (2 * Θ ^ 1050000) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * Θ ^ 1260000 := by ring
    have hSixThetaPowLe : 6 * Θ ^ 1260300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ hX
      nlinarith [pow_nonneg hThetaNonneg 1260300]
    calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
          (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
          (2 * Θ ^ 1260000) * (3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ))) :=
          mul_le_mul hfst hThetaWeightedSumLe (by positivity) (by positivity)
      _ = 6 * Θ ^ 1260300 * T ^ (-(13 / 20 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right hSixThetaPowLe ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm

end ZetaTheory.SieveParams.IndexSize.PowerBudget
