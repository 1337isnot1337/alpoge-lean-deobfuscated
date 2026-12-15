/- Reading edition
Derives prime lower bounds, admissible window inclusions, logarithmic depth bounds, and
square-root error inequalities for every active prime under the parameter set and
zero-error harmonic balance assumptions.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

theorem exists_prime_admissibility_bounds : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, segmentDegree β r < (P : ℕ) ∧ 3 * scaledHeight2 h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ admissibleWindow (P : ℕ)) ∧
      Real.exp (logTwoIndex η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) * Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤
        PrimePowerApproximation.lowDigitSum sc 1 * (3 * scaledHeight2 h * shiftedLevelCount β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc hN hR P hP
  have hE := hR.env
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.betaPos
  have hHPos : 0 < h := hN.h_pos
  have hη := hN.etaPos
  have hTwentyLeTheta : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.beta_le_one_twentieth]
    linarith [hR.hInvBetaLeTheta]
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaLeT : Θ ≤ sc.T := (le_self_pow₀ hOneLeTheta (by norm_num : (10 : ℕ) ≠ 0)).trans hE.powerBound2
  have hTTenthLeH : sc.T ^ 10 ≤ h := hE.threshold_le_half
  have hTLeH2 : sc.T ≤ h := (le_self_pow₀ hOneLeT (by norm_num : (10 : ℕ) ≠ 0)).trans hTTenthLeH
  have hOneLeHMulT : 1 ≤ h * sc.T := by nlinarith
  have hHMulTLeLo : h * sc.T ≤ sc.lo := (le_self_pow₀ hOneLeHMulT (by norm_num : (10 : ℕ) ≠ 0)).trans hE.lamLower
  have hHundredHLeHMulT : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left hHundredLeT hHPos.le
  have hLoLeP : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.bounded2 P hP).1
    exact_mod_cast this
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.bounded2 P hP).2
    exact_mod_cast this
  have hHundredHLeP : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have hExpMulExpNeg : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hOneLeExpMulT : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := hExpMulExpNeg.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.scaled_bound_le.trans hThetaLeT) hEpos.le
  have hTMulTLeH : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ hOneLeT (show 2 ≤ 10 by norm_num)
    nlinarith
  have hTLeHMulExp : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left hOneLeExpMulT hTPos.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right hTMulTLeH hEpos.le
  have hNLogPLeTheta : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 hPLeY
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.secondUpperBound
  refine ⟨?_, ?_, by linarith, ?_, ?_, hNLogPLeTheta, ?_⟩
  · have : ((segmentDegree β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.hSizeLeTheta]
    exact_mod_cast this
  · unfold scaledHeight2
    linarith
  · intro μ h1 h2
    rw [w.uniform_zilber_pink_of_reduction.1]
    exact ⟨by linarith, by linarith⟩
  · have hEtaLeInvTwoThousand : η ≤ 1 / 2000 := by linarith [hN.etaLe, hN.beta_le_one_twentieth]
    have hk : ((logTwoIndex η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold logTwoIndex
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have hExpEtaLeOneAddTwiceEta : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((logTwoIndex η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have hIndexLeT : ((segmentDegree β r : ℕ) : ℝ) ≤ sc.T := hR.hSizeLeTheta.trans hThetaLeT
    have hNLogPNonneg : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have hNLogLeT : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := hNLogPLeTheta.trans hThetaLeT
    have hPrimeTermSqBound : logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n =
          (((segmentDegree β r : ℕ) : ℝ) + 1) * ((segmentDegree β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold logPrimeErrorBound
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((segmentDegree β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((segmentDegree β r : ℕ) : ℝ) + 1) * ((segmentDegree β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((segmentDegree β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((segmentDegree β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 hIndexLeT 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA hNLogLeT hNLogPNonneg (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos hTPos 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt hPrimeTermSqBound
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (GridParameters Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) * Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) * Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have hInvTLeLowDigitSum : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hOneLeIndex : (1 : ℝ) ≤ ((shiftedLevelCount β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.one_le_r
      unfold shiftedLevelCount
      push_cast
      linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]
    have hTwoLeTSixth : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ hOneLeT (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have hTwoTFourLeH : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right hTwoLeTSixth (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := hTTenthLeH
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hTPos]
      nlinarith
    have hA : 4 * h ≤ 3 * scaledHeight2 h * ((shiftedLevelCount β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((shiftedLevelCount β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hOneLeIndex hHPos.le
      unfold scaledHeight2
      nlinarith
    have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_nonneg hTPos.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ PrimePowerApproximation.lowDigitSum sc 1 * (3 * scaledHeight2 h * ((shiftedLevelCount β r : ℕ) : ℝ)) :=
        mul_le_mul hInvTLeLowDigitSum hA (by linarith) hLowDigitSumNonneg

end ZetaTheory.SieveParams.RampTable
