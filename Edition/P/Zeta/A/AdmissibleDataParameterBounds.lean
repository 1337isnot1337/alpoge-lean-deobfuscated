/- Reading edition
Extracts explicit numeric consequences from admissible local data, including κ ≥ 1,
polynomial bounds on m and κ(m+1) by T^{1/1000}, and a power-of-two bound dominating every
bounded parameter product.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.FullBandAssembly.AdmissibleBounds2

open ZeroEstimates

theorem admissible_param_bounds {ce C c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h η ε Θ : ℝ} {m κ kl logTwoSteps N R : ℕ}
    (hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (twoFifths h : ℝ) ∧ (twoFifths h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (fixedBound cf : ℕ) (β : ℝ), fixedBound ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (fixedBound : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.scale9
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hHundredLeT
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hh : 0 < h := hS.hh
  have hTSqLeH : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega : 2 ≤ c)).trans hs.hPowLeH
  have hTLeH : sc.T ≤ h := by nlinarith
  have hHLeHT : h ≤ h * sc.T := by nlinarith
  have hHundredMulLe : 100 * h ≤ h * sc.T := by nlinarith
  have hOneLeHT : 1 ≤ h * sc.T := by nlinarith
  have hHTLePow : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ hOneLeHT hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.weightSum3
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLoLeY : sc.lo ≤ sc.Y := le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2
  have hHTPowLeY : (h * sc.T) ^ c ≤ sc.Y := hs.lamLower.trans hLoLeY
  have hY : h * sc.T ≤ sc.Y := hHTLePow.trans hHTPowLeY
  have hOneLeY : 1 ≤ sc.Y := by linarith
  have hYPos : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.one_le_n
  have hYLeYPow : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ hOneLeY hn1
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg hYPos.le _
  have hG : h * sc.T ≤ sc.G := hHTLePow.trans hs.scaleCondition
  have hHLeG : h ≤ sc.G := hHLeHT.trans hG
  have hHundredLeG : (100 : ℝ) ≤ sc.G := hHundredLeT.trans sc.threshold_le_half
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaPowThreeThousandLeT : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hc).trans hS.hThetaPowBound
  have hThetaLeT : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ hOneLeTheta hc1 : Θ ≤ Θ ^ c).trans hS.hThetaPowBound
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg hThetaNonneg 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg hThetaNonneg 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le hThetaPowThreeThousandLeT
  have hThetaMulSuccLeCube : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ hThetaNonneg
    nlinarith
  have hYPowLeTwoPow : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos hYPos (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (twoFifths h : ℝ) = 2 / 5 * h := by
    unfold twoFifths
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.hKeyEq]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.hmLeTheta2
    nlinarith
  · have hm := hS.hmLeTheta2
    have hk := hS.hKappaLeTheta
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) hThetaNonneg
    linarith
  · have hτ : 0 < sc.τ := sc.tauPos
    have hTLeTauMulH : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.tauLower hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ hOneLeY (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left hTLeTauMulH hYPowNonneg
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le hYPowNonneg)
    have hTauYPowLeTauTwoPow : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left hYPowLeTwoPow hτ.le
    rw [hsplit] at hTauYPowLeTauTwoPow
    nlinarith [p1, p2, hTauYPowLeTauTwoPow]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have hHGSqLeGCube : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hHLeG (sq_nonneg sc.G)
      have hGCubeEq : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [hGCubeEq]
      exact this
    have hOneLeGCube : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have hKappaLeG : (κ : ℝ) ≤ sc.G := hS.hKappaLeTheta.trans (hThetaLeT.trans sc.threshold_le_half)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul hKappaLeG (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro fixedBound cf β hCf hcf hβ hBetaLeH
    have hSquareSiteLeY : (fixedBound : ℝ) ≤ sc.Y := by
      have : (fixedBound : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.hThetaLower3]
    have hSquareSitePowLeYPow : (fixedBound : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hSquareSiteLeY m).trans (pow_le_pow_right₀ hOneLeY hS.mLeN)
    have hBetaTNonneg : 0 ≤ β * sc.T := mul_nonneg hβ.le hTPos.le
    have hBetaTLeHT : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hBetaLeH hTPos.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ hBetaTNonneg hb).trans (one_le_pow₀ hOneLeHT)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ hBetaTNonneg hBetaTLeHT c)
    have hBetaTPowLeYPow : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (hHTPowLeY.trans hYLeYPow)
    calc (fixedBound : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right hSquareSitePowLeYPow hYPowNonneg) hBetaTPowLeYPow (pow_nonneg hBetaTNonneg _) (mul_nonneg hYPowNonneg hYPowNonneg)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := hYPowLeTwoPow

end ZetaTheory.Base.FullBandAssembly.AdmissibleBounds2
