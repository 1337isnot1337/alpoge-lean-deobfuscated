/- Reading edition
Collects elementary comparisons between the indexed error scales of a scaling datum,
including monotonicity in the index, a root-power absorption bound, and the deduction of Θ
≤ T^(1/2000) from Θ^c ≤ T.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem low_digit_sum_nonneg (sc : InfiniteDepthScaling) (k : ℕ) : 0 ≤ PrimePowerApproximation.lowDigitSum sc k := by
  unfold PrimePowerApproximation.lowDigitSum
  exact Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _

theorem scale_one_le_scale_five (sc : InfiniteDepthScaling) : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  unfold PrimePowerApproximation.lowDigitSum
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_T]) (by norm_num)

theorem rpow_mul_scale_five_le_scale_six_sq (sc : InfiniteDepthScaling) : sc.T ^ (1 / 2000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  unfold PrimePowerApproximation.lowDigitSum
  rw [← Real.rpow_add hTPos4, ← Real.rpow_mul_natCast hTPos4.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem approximation_error_le_scale_five {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {τ hh : ℝ} (hTauNonneg : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (hhNonneg2 : 0 ≤ hh) (hHLeT : hh ≤ sc.T) : hKBound6 τ hh ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have hSixteenLeT : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hTauNonneg hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul hTPos4.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ hHLeT hhNonneg2 (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one hTPos4.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hFourLeSqrtT : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hSixteenLeT (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hTPos4]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hFourLeSqrtT (by positivity)
  have hInvSqrtTLeSq : sc.T ^ (-(1 : ℝ) / 2) ≤ PrimePowerApproximation.lowDigitSum sc 5 ^ 2 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_mul_natCast hTPos4.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ PrimePowerApproximation.lowDigitSum sc 5 ^ 2 := by linarith
  unfold hKBound6
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (PrimePowerApproximation.lowDigitSum sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = PrimePowerApproximation.lowDigitSum sc 5 := Real.sqrt_sq (low_digit_sum_nonneg sc 5)

theorem le_rpow_two_thousandth_of_pow_le {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hThetaNonneg : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem level_count_le_rpow_one_div_thousand {c : ℕ} (hc : 2000 ≤ c) {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} (hN : ParameterSet h η β r k₀)
    (hR : ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0) :
    (shiftedLevelCount β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.prime_power_scale_of_bounds.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one hOneLeT
  have hr : (2 * r : ℝ) ≤ segmentDegree β r := by
    have hβ := hN.betaPos
    have hβ' := hN.beta_le_one_twentieth
    have hRatioLeCeil : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := le_rpow_two_thousandth_of_pow_le hOneLeT hc hR.env.powerBound2
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hTwoLeTenRpow : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have hRField := hR.hSizeLeTheta
  have hScalarCondition : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem le_sqrt_mul_rpow_mul_sqrt_of_sq_le {x coeffC2 T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ coeffC2 * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |coeffC2| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |coeffC2| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|coeffC2| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |coeffC2| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem quadratic_error_bound {A P S lowerVal δ ε t scaleW scaleV M coeffC2 coeffB5 coeffA2 : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ lowerVal) (hS : S ^ 2 ≤ A ^ 2 + coeffA2 * scaleV ^ 2 * M)
    (hANonneg4 : 0 ≤ A) (hA : A ≤ Real.sqrt |coeffC2| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |coeffC2| * t * Real.sqrt M)) (hDeltaLower3 : 0 ≤ δ) (hδ : δ ≤ 2 * scaleW * Real.sqrt M + 12 * scaleW)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |coeffB5| * scaleW * Real.sqrt M) (hScalarCondition : 0 ≤ t) (hFactorNonneg10 : 0 ≤ scaleW) (hte : t * scaleW ≤ scaleV ^ 2)
    (hSizeNonneg3 : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|coeffA2| + 14 * Real.sqrt |coeffC2| + 3 * Real.sqrt |coeffC2| * |coeffB5|) * scaleV ^ 2 * M ≤ lowerVal := by
  set q := Real.sqrt |coeffC2| with hq
  set m := Real.sqrt M with hm
  have hqNonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt hSizeNonneg3
  have hADeltaLe : A * δ ≤ 14 * q * scaleV ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * scaleW * m + 12 * scaleW) :=
      mul_le_mul hA hδ hDeltaLower3 (by positivity)
    have s2 : (q * t * m) * (2 * scaleW * m + 12 * scaleW) = q * (t * scaleW) * (2 * (m * m) + 12 * m) := by ring
    have hQuadLe3 : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have hQuadraticFactorLe : q * (t * scaleW) * (2 * (m * m) + 12 * m) ≤ q * (t * scaleW) * (14 * M) :=
      mul_le_mul_of_nonneg_left hQuadLe3 (by positivity)
    have hProductFactorLeSq : q * (t * scaleW) * (14 * M) ≤ q * scaleV ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte hqNonneg) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |coeffB5| * scaleV ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|coeffB5| * scaleW * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|coeffB5| * scaleW * m) = 3 * q * |coeffB5| * (t * scaleW) * (m * m) := by ring
    have hQuadLe3 : 3 * q * |coeffB5| * (t * scaleW) * (m * m) ≤ 3 * q * |coeffB5| * scaleV ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 hQuadLe3
    linarith
  have hCoeffLeAbsScaled : coeffA2 * scaleV ^ 2 * M ≤ |coeffA2| * scaleV ^ 2 * M := by
    have : 0 ≤ scaleV ^ 2 * M := by positivity
    nlinarith [le_abs_self coeffA2]
  nlinarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
