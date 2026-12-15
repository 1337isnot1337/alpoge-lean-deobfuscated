/- Reading edition
Combines polynomial decay estimates and parameter bounds at scale T = R³⁰ to bound the
aggregate error by εR⁻³¹.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CombinedErrorBounds

set_option maxHeartbeats 800000 in
theorem combined_error_le_eps_mul_neg_pow {cardBound T β betaScale2 k ε t lo tolerance2 ny fNorm coordNorm2 Or : ℝ} (hT : 100 ≤ cardBound) (hTEq12 : T = cardBound ^ 30)
    (hβ : 0 < β) (hBetaLe20 : β ≤ betaScale2) (hk : 0 ≤ k)
    (hOr : Or = k * betaScale2 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * cardBound) ≤ ε) (hEpsBound18 : ε ≤ β) (hTNonneg12 : 0 ≤ t) (ht : t ≤ β * cardBound ^ 3) (hLoPos3 : 0 ≤ lo)
    (hlo : lo ≤ β * cardBound ^ 3) (hWNonneg13 : 0 ≤ tolerance2) (hDecayBound : tolerance2 ≤ cardBound ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ cardBound ^ 6) (hF0 : 0 ≤ fNorm) (hF : fNorm ^ 2 ≤ cardBound) (hCoordNormNonneg : 0 ≤ coordNorm2) (hω : coordNorm2 ^ 2 ≤ cardBound ^ 6 + 1) :
    t * tolerance2 + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * fNorm + ε * ny) +
      coordNorm2 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * betaScale2) + lo * tolerance2 +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * betaScale2 ^ 2) + t * fNorm * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / betaScale2))) ≤
      ε * cardBound ^ (-31 : ℤ) := by
  have hu : 0 < cardBound := by linarith
  have hActivityPos : 0 < betaScale2 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := cardBound⁻¹ with hWitness
  have hVPos : 0 < v := inv_pos.mpr hu
  have huv : cardBound * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [hWitness, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, cardBound ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have hVPowAntitone : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one hVPos.le (by linarith) h
  have hz : ∀ n : ℕ, cardBound ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, hWitness, inv_pow]
  have hTNegPow : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [hTEq12, zpow_neg, zpow_natCast, ← pow_mul, hWitness, inv_pow]
  have hTNegEight : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, hTNegPow]
  have hTNegNine : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, hTNegPow]
  have hTNegTwenty : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hTNegPow]
  have h31 : cardBound ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have hFactorLePow : tolerance2 ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at hDecayBound
    exact hDecayBound
  have hTSq : T ^ 2 = cardBound ^ 60 := by rw [hTEq12]; ring
  have hSqrtT : √T = cardBound ^ 15 := by
    rw [hTEq12, show cardBound ^ 30 = (cardBound ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hTSq, hTNegNine, hTNegEight, hSqrtT] at hOr
  rw [hTNegTwenty, hTNegNine, hTNegEight, h31]
  have hLeOfSqLe : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ cardBound ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ cardBound ^ 3 := hLeOfSqLe _ _ hy0 (by positivity) (by nlinarith)
  have hFLeCardBound : fNorm ≤ cardBound := hLeOfSqLe _ _ hF0 hu.le (by nlinarith)
  have hDoubleCubeBound : coordNorm2 ≤ 2 * cardBound ^ 3 := hLeOfSqLe _ _ hCoordNormNonneg (by positivity) (by nlinarith)
  have hNySuccLe : ny + 1 ≤ 2 * cardBound ^ 3 := by linarith
  have hBetaLe : β ≤ 2 * ε * cardBound := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * cardBound)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * cardBound ^ 4 := by
    calc t ≤ β * cardBound ^ 3 := ht
      _ ≤ (2 * ε * cardBound) * cardBound ^ 3 := by gcongr
      _ = 2 * ε * cardBound ^ 4 := by ring
  have hW : cardBound ^ 60 * (6 * (4 * v ^ 270) * cardBound ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : cardBound ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : cardBound ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have hOrEq : Or = k * betaScale2 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * betaScale2 * β) * hW
  have hVPowSumLe : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := hVPowAntitone 180 195 (by norm_num); linarith
  have hVPowSumNonneg : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ betaScale2 * (25 * v ^ 180) := mul_le_mul hBetaLe20 hVPowSumLe hVPowSumNonneg hActivityPos.le
  have hOrDivLeBeta : Or / (k * betaScale2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h hActivityPos), hOrEq]
      have := mul_le_mul_of_nonneg_left hVPowSumLe (mul_nonneg (mul_nonneg h.le hActivityPos.le) hβ.le)
      linarith
  have hBetaOrDivSqLeBeta : β * Or / (k * betaScale2 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos hActivityPos 2)), hOrEq]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le hActivityPos.le) hβ.le)
      linarith
  have hSqrtOrDivLe : √(2 * Or / k) / betaScale2 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ hActivityPos]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * betaScale2) ^ 2 := by
        rw [div_le_iff₀ h, hOrEq]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) hActivityPos.le)
        have : 0 ≤ k * betaScale2 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * betaScale2) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * betaScale2 := Real.sqrt_sq (by positivity)
  have hBetaPowLeEps : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * cardBound) * v ^ 600 := by gcongr
      _ = 40 * ε * (cardBound ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 599 (by norm_num)) (by linarith)
  have hOrDivLeEps : Or / (k * betaScale2) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * betaScale2) ≤ 25 * β * v ^ 180 := hOrDivLeBeta
      _ ≤ 25 * (2 * ε * cardBound) * v ^ 180 := by gcongr
      _ = 50 * ε * (cardBound ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 179 (by norm_num)) (by linarith)
  have hLoMulLeEps : lo * tolerance2 ≤ 2 * ε * v ^ 85 := by
    calc lo * tolerance2 ≤ (β * cardBound ^ 3) * v ^ 145 := mul_le_mul hlo hFactorLePow hWNonneg13 (by positivity)
      _ ≤ ((2 * ε * cardBound) * cardBound ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (cardBound ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 141 (by norm_num)) (by linarith)
  have hBetaNyPowLeEps : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * cardBound) * (2 * cardBound ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (cardBound ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 236 (by norm_num)) (by linarith)
  have hBetaOrDivSqLeEps : β * Or / (k * betaScale2 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * betaScale2 ^ 2) ≤ 25 * β * v ^ 180 := hBetaOrDivSqLeBeta
      _ ≤ 25 * (2 * ε * cardBound) * v ^ 180 := by gcongr
      _ = 50 * ε * (cardBound ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / betaScale2 ≤ 12 * v ^ 90 := by
    have := hVPowAntitone 90 270 (by norm_num); linarith
  have hScaledSumLeEps : t * fNorm * (4 * v ^ 270 + √(2 * Or / k) / betaScale2) ≤ 24 * ε * v ^ 85 := by
    calc t * fNorm * (4 * v ^ 270 + √(2 * Or / k) / betaScale2) ≤ (2 * ε * cardBound ^ 4) * cardBound * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (cardBound ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * cardBound ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (cardBound ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * betaScale2) + lo * tolerance2 + β * (ny + 1) * v ^ 240 + β * Or / (k * betaScale2 ^ 2) +
      t * fNorm * (4 * v ^ 270 + √(2 * Or / k) / betaScale2) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have hVCubeLe : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hVPos.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * betaScale2) + lo * tolerance2 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * betaScale2 ^ 2) + t * fNorm * (4 * v ^ 270 + √(2 * Or / k) / betaScale2)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have hScaledSqrtLe : coordNorm2 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * betaScale2) + lo * tolerance2 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * betaScale2 ^ 2) + t * fNorm * (4 * v ^ 270 + √(2 * Or / k) / betaScale2))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * cardBound ^ 3) * (ε * v ^ 41) := mul_le_mul hDoubleCubeBound hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (cardBound ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * tolerance2 ≤ 2 * ε * v ^ 85 := by
    calc t * tolerance2 ≤ (2 * ε * cardBound ^ 4) * v ^ 145 := mul_le_mul ht' hFactorLePow hWNonneg13 (by positivity)
      _ = 2 * ε * (cardBound ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 141 (by norm_num)) (by linarith)
  have hPowMulSumLeEps : 4 * v ^ 270 * (t * fNorm + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : cardBound ^ 3 ≤ cardBound ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * fNorm + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * cardBound ^ 4) * cardBound + ε * cardBound ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (cardBound ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hVPowAntitone 85 265 (by norm_num)) (by linarith)
  have hVPowLe : v ^ 85 ≤ v ^ 38 := hVPowAntitone 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := hVPowAntitone 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left hVPowLe hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.CombinedErrorBounds
