/- Reading edition
Derives simultaneous bounds for dimension factors, growth terms and inverse power errors
from the prescribed exponent relations and logarithmic scale constraints.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScalingConsequences

theorem chain_scaling_bounds {T β Y d supportedSet : ℝ} {n R a cH aH combinedExponent shiftedExponent c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hOneLeD11 : 1 ≤ d) (hd : d ≤ T) (hOneLeB6 : 1 ≤ supportedSet) (hExpNonneg3 : supportedSet ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (hBetaLeY : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (hNLogLe4 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * shiftedExponent + 5) (hAHDef : aH = a * cH) (hExpDef2 : combinedExponent = aH + a + 200) (hWeightLower : 2 ≤ shiftedExponent)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * shiftedExponent))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * shiftedExponent))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * shiftedExponent))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * supportedSet * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ combinedExponent ∧
    (50 * supportedSet * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ combinedExponent ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * shiftedExponent))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * shiftedExponent))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hTPowPos : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos hTPos k
  have hDNonneg : (0 : ℝ) ≤ d := by linarith
  have hTenThousandLeTSq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) hTPos.le]
  have ha0 : a ≠ 0 := by omega
  have hTPowSplit : T ^ a = T ^ (20 * shiftedExponent) * T ^ 5 := by rw [ha, pow_add]
  have hHundredLeTPow : (100 : ℝ) ≤ T ^ (20 * shiftedExponent) := hT.trans (le_self_pow₀ hOneLeT (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDNonneg (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) hDNonneg
  have hScaledRDLeTFifth : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT hTenThousandLeTSq (by norm_num) hTPos.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (hTPowPos 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDNonneg (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * shiftedExponent))⁻¹ := by
    rw [hTPowSplit, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * shiftedExponent))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * shiftedExponent))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * shiftedExponent))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (hTPowPos 5)).2 hScaledRDLeTFifth) (inv_nonneg.2 (hTPowPos _).le)
      _ = (T ^ (20 * shiftedExponent))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (hTPowPos a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * shiftedExponent))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * shiftedExponent))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * shiftedExponent))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hHundredLeTPow
    linarith [h4, hX, hE]
  have hBetaPos : 0 < β := by linarith
  have hOneLeBetaT : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hBetaTPos : 0 < β * T := by linarith
  have hTLeBetaT : T ≤ β * T := le_mul_of_one_le_left hTPos.le hβ
  have hBetaTPowLeMulPow : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (hTPowPos a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg hBetaPos.le (hTPowPos a).le) hBetaTPowLeMulPow _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hAHDef]; congr 1
  have hBetaTPowPos : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos hBetaPos (hTPowPos a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ hTPos.le hTLeBetaT a) (hTPowPos a).le (pow_pos hBetaTPos _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaT (by omega)
        _ ≤ Y := hBetaLeY
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos hBetaTPowPos (hTPowPos a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := hNLogLe4
      _ ≤ T ^ 20 := le_self_pow₀ hOneLeT (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ combinedExponent := by
    intro Q hQAux hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ hTPos.le hTLeBetaT 200)) hG hBetaTPowPos.le (pow_pos hBetaTPos _).le
      _ = (β * T) ^ combinedExponent := by rw [← pow_add, hExpDef2]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * supportedSet * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * supportedSet * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hExpNonneg3 (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (hTPowPos 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (hTPowPos 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * supportedSet * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (hTPowPos 20).le
  have hProductLeBetaTPow : 50 * supportedSet * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ combinedExponent :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ hOneLeT (by norm_num)))
  have h7 : (50 * supportedSet * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ combinedExponent := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * supportedSet * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hScaledRDInvPowLeOne : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have hRDLeTwiceTSq : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDNonneg (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRDLeTwiceTSq (by norm_num)) (hTPowPos 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (hTPowPos 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ hOneLeT (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (hTPowPos a)).2 hnum
  have hDSqInvPowSqrtBound : 100 * d ^ 2 * (T ^ (20 * shiftedExponent))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (hTPowPos 10).le
    have hDSqLeTSq : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hDNonneg hd 2
    have hTFifteenLeTPow : T ^ 15 ≤ T ^ (20 * shiftedExponent) := pow_le_pow_right₀ hOneLeT (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * shiftedExponent))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * shiftedExponent) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (hTPowPos _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDSqLeTSq (hTPowPos 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (hTPowPos 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * shiftedExponent) := by rw [one_mul]; exact hTFifteenLeTPow
  have hInvTPowLeInvPowSq : (T ^ (20 * shiftedExponent))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (hTPowPos _) (pow_le_pow_right₀ hOneLeT (by omega))
  exact ⟨h1, h2, h3, h4, h5, hProductLeBetaTPow, h7, hScaledRDInvPowLeOne, hDSqInvPowSqrtBound, hInvTPowLeInvPowSq⟩

end ZeroEstimates.Field.Quantitative2.ScalingConsequences
