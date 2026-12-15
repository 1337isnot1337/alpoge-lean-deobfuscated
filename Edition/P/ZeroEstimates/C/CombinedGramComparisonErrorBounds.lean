/- Reading edition
Bounds a square root error by 9T⁻³ and combines the remaining error estimates to obtain a
bound of ε times the base scale raised to −31.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.LowerBound.GramComparisonErrors

theorem sqrt_error_le_nine_mul_inv_cube {T β betaScale2 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hBetaLe16 : β ≤ betaScale2) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * betaScale2 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / betaScale2 ≤
      9 * T ^ (-3 : ℤ) := by
  have hTPos4 : 0 < T := by linarith
  have hParamPos : 0 < betaScale2 := by linarith
  have hBetaPos5 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hTPos4
  have hTMulY : T * y = 1 := mul_inv_cancel₀ hTPos4.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have hTPowNegNine : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have hTPowNegEight : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have hExpEqPow2 : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [hTPowNegNine, hTPowNegEight, hExpEqPow2]
  have hss : √T * √T = T := Real.mul_self_sqrt hTPos4.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hSqrtMulOne : √T * y * √T = 1 := by rw [mul_right_comm, hss, hTMulY]
  have hSqrtTMulYNonneg : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs hSqrtTMulYNonneg
    linarith
  have hKeyEq5 : 2 * (k * betaScale2 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * betaScale2 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [hKeyEq5, hTMulY, one_pow, one_mul]
  have hYsixPos : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * betaScale2 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * betaScale2 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * betaScale2 * β * (4 * y ^ 6) ≤ (3 * betaScale2 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hParamPos.le hYsixPos.le) (sub_nonneg.2 hBetaLe16),
      mul_nonneg (mul_nonneg hParamPos.le hYsixPos.le) hBetaPos5]
  have h4 : √(2 * betaScale2 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * betaScale2 * y ^ 3 := by
    calc _ ≤ √((3 * betaScale2 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * betaScale2 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * betaScale2 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / betaScale2 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ hParamPos]; linarith
  have hYNineLeYCube : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem combined_error_le_eps_mul_inv_pow {cardBound2 T β ε t nz hPhiControl coordNorm o₂ tolerance2 loMulQ Q offsetE o₁ g : ℝ} (hT : 100 ≤ cardBound2) (hTEq5 : T = cardBound2 ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * cardBound2) ≤ ε) (hTNonneg8 : 0 ≤ t) (ht : t ≤ β * cardBound2 ^ 3) (hNzNonneg : 0 ≤ nz) (hz : nz ≤ β * cardBound2 ^ 4)
    (hPhiNonneg7 : 0 ≤ hPhiControl) (hΦ : hPhiControl ≤ cardBound2 ^ 3) (hNormNonneg7 : 0 ≤ coordNorm) (hω : coordNorm ≤ 2 * cardBound2 ^ 3) (hErrorTwoNonneg : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (hDecayNonneg : 0 ≤ tolerance2) (hDecayBound : tolerance2 ≤ cardBound2 ^ (-145 : ℤ)) (hQPos9 : 0 ≤ Q) (hQ : Q ≤ 3 * cardBound2 ^ 3)
    (hLoMulNonneg : 0 ≤ loMulQ) (hl : loMulQ ≤ 3 * β * cardBound2 ^ 3) (hEOffset : offsetE = 20 * β * T ^ (-20 : ℤ)) (hOOneNonneg2 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (hPhiControl + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ loMulQ * tolerance2 + Q * (20 * β * T ^ (-20 : ℤ)) + β * (hPhiControl + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * tolerance2 - -offsetE + o₂ * (nz + ε * hPhiControl) + coordNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * cardBound2 ^ (-31 : ℤ) := by
  subst hTEq5 hEOffset
  have hTPos4 : 0 < cardBound2 := by linarith
  have hBetaPos5 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have hBetaLeEpsMul : β ≤ ε * (2 * cardBound2) := (div_le_iff₀ (by positivity)).mp hε
  set x := cardBound2⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr hTPos4
  have hScaleMulX : cardBound2 * x = 1 := mul_inv_cancel₀ hTPos4.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have hXLeOne : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have hScalePowNonneg : ∀ n : ℕ, 0 ≤ cardBound2 ^ n := fun n => pow_nonneg hTPos4.le n
  have red : ∀ k m : ℕ, cardBound2 ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, hScaleMulX, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le hXLeOne (Nat.succ_ne_zero m)).trans hx1
  have hPowDecay : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have hExpEqPow2 : (cardBound2 ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hTPowNegEight : (cardBound2 ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hTPowNegNine : (cardBound2 ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hInvPowEqXSixHundred : (cardBound2 ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hNegPowEq : cardBound2 ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have hNegPowEqXThirtyOne : cardBound2 ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [hExpEqPow2] at ho₂
  rw [hTPowNegEight] at ho₁
  rw [hTPowNegEight, hTPowNegNine, hInvPowEqXSixHundred] at hg
  rw [hNegPowEq] at hDecayBound
  rw [hInvPowEqXSixHundred, hNegPowEqXThirtyOne]
  have hOneLeScaleCube : 1 ≤ cardBound2 ^ 3 := one_le_pow₀ (by linarith)
  have hPhiAddOneLe : hPhiControl + 1 ≤ 2 * cardBound2 ^ 3 := by linarith
  have hA : t * tolerance2 ≤ 2 * ε * x ^ 141 :=
    calc t * tolerance2 ≤ (β * cardBound2 ^ 3) * x ^ 145 := mul_le_mul ht hDecayBound hDecayNonneg (mul_nonneg hBetaPos5 (hScalePowNonneg 3))
      _ ≤ (ε * (2 * cardBound2) * cardBound2 ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBetaLeEpsMul (hScalePowNonneg 3)) (hxp 145)
      _ = 2 * ε * (cardBound2 ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * cardBound2)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (cardBound2 ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * cardBound2) * cardBound2 ^ 4 := hz.trans (mul_le_mul_of_nonneg_right hBetaLeEpsMul (hScalePowNonneg 4))
  have hEpsPhiLe : ε * hPhiControl ≤ ε * cardBound2 ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * hPhiControl) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * hPhiControl) ≤ (9 * x ^ 90) * (ε * (2 * cardBound2) * cardBound2 ^ 4 + ε * cardBound2 ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg hNzNonneg (mul_nonneg hε0.le hPhiNonneg7))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (cardBound2 ^ 5 * x ^ (5 + 85)) + 9 * ε * (cardBound2 ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : loMulQ * tolerance2 ≤ 3 * β * x ^ 142 :=
    calc loMulQ * tolerance2 ≤ (3 * β * cardBound2 ^ 3) * x ^ 145 :=
        mul_le_mul hl hDecayBound hDecayNonneg (mul_nonneg (mul_nonneg (by norm_num) hBetaPos5) (hScalePowNonneg 3))
      _ = 3 * β * (cardBound2 ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * cardBound2 ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) hBetaPos5) (hxp 600))
      _ = 60 * β * (cardBound2 ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have hBetaPhiPowLe : β * (hPhiControl + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (hPhiControl + 1) * x ^ 240 ≤ β * (2 * cardBound2 ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhiAddOneLe hBetaPos5) (hxp 240)
      _ = 2 * β * (cardBound2 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have hNzPowLe : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * cardBound2 ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (cardBound2 ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := hPowDecay 142 454
  have s2 := hPowDecay 142 94
  have hPowDecayLong := hPowDecay 142 123
  simp only [Nat.reduceAdd] at s1 s2 hPowDecayLong
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have hBetaMulFirstDecay := mul_le_mul_of_nonneg_left s1 hBetaPos5
    have hBetaMulSecondDecay := mul_le_mul_of_nonneg_left s2 hBetaPos5
    have hBetaMulLongDecay := mul_le_mul_of_nonneg_left hPowDecayLong hBetaPos5
    linarith
  have hOOneLe : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (hPhiControl + 1) * x ^ 240 ≤ (2 * cardBound2 ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right hPhiAddOneLe (hxp 240)
      _ = 2 * (cardBound2 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have hPowReduce : cardBound2 * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have hEpsSqMulOOneLe : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left hOOneLe (sq_nonneg ε)
  have hTwoEpsMulGLe : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have hEpsBetaPowLe : ε * (β * x ^ 142) ≤ ε * (ε * (2 * cardBound2) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeEpsMul (hxp 142)) hε0.le
  have hEpsProductEq : ε * (ε * (2 * cardBound2) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← hPowReduce]; ring
  have hPowDecayShifted := hPowDecay 140 96
  have hPowDecayBase := hPowDecay 140 0
  simp only [Nat.reduceAdd] at hPowDecayShifted hPowDecayBase
  have hEpsSqMulShiftedDecay := mul_le_mul_of_nonneg_left hPowDecayShifted (sq_nonneg ε)
  have hEpsSqMulBaseDecay := mul_le_mul_of_nonneg_left hPowDecayBase (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have hEpsSqMulPowNonneg : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have hKeyEq5 : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [hEpsSqMulOOneLe, hTwoEpsMulGLe, hEpsBetaPowLe, hEpsProductEq, hEpsSqMulShiftedDecay, hEpsSqMulBaseDecay, hEpsSqMulPowNonneg]
  have hSqrtErrorLe : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt hKeyEq5
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : coordNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc coordNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * cardBound2 ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω hSqrtErrorLe (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hScalePowNonneg 3))
      _ = 10 * ε * (cardBound2 ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (hPowDecay 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (hPowDecay 31 567) hε0.le
  have hEpsDecayFiftyThree := mul_le_mul_of_nonneg_left (hPowDecay 31 53) hε0.le
  have hEpsDecayFiftyFive := mul_le_mul_of_nonneg_left (hPowDecay 31 55) hε0.le
  have hEpsDecayThirtyFive := mul_le_mul_of_nonneg_left (hPowDecay 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 hEpsDecayFiftyThree hEpsDecayFiftyFive hEpsDecayThirtyFive
  have hEpsPowNonneg : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.GramComparisonErrors
