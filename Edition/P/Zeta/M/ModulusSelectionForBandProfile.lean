/- Reading edition
Proves elementary power and logarithm inequalities in Θ and T, and uses them to choose a
modulus q of controlled size that admits approximations for the band indicator profile.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.B.BandIndicatorProfileProperties
public import P.Zeta.E.ExponentialAndPowerScaleBounds
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ModulusSelection4

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.DefectVanishesOn

theorem theta_mul_add_two_le_cube {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem linear_theta_le_pow {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hThetaPos : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk hThetaPos
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem theta_pow_le_root_T {Θ T : ℝ} (hΘ : 1 ≤ Θ) (hTPos4 : 0 < T) {k c : ℕ} (hThousandKLeC : 1000 * k ≤ c) (hPowLeExp : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos4.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hPowLeExp

theorem log_modulus_le {T T' Θ : ℝ} {e m : ℕ} (hTPos4 : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (hmLeTheta : (m : ℝ) ≤ Θ)
    (hLogTNonneg5 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hLogThree : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have hThetaPos : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) hmLeTheta
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul hmLeTheta hLogThree (Real.log_nonneg (by norm_num)) hThetaPos
  push_cast
  linarith

theorem log_ceil_max_le_half {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (hLogALe3 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (hLogBLe : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (hScaledLe11 : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have hThetaPos : 0 ≤ Θ := by linarith
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKThetaNonneg : 0 ≤ (k : ℝ) * Θ := mul_nonneg hKNonneg hThetaPos
  have heEstimate2 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have hLogMaxBound : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have hQNonneg2 : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos heEstimate2)
  have hCeilPos : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast hQNonneg2
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log hCeilPos h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem exists_modulus_for_band_profile (hH : ZeroEstimates.BandApproximantExists) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ),
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ZeroEstimates.crossEnergy sc.n (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps)
          fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0)
        (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps)
          fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.VanishingWeights sc q (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps)
          fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  obtain ⟨baseConst, hD⟩ := DefectVanishesOn.exists_const_for_balance_and_scale 0 (max cF C)
  refine ⟨max baseConst (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R hS i₀ hi₀ e he
  have hBaseLe : baseConst ≤ c := le_trans (le_max_left _ _) hc
  have hBigLe : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPos : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) hHundredLeTheta
  have hPowLeExp : Θ ^ c ≤ sc.T := hS.hThetaPowBound
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.hTwoLeN2 hS.scale9.scaled_linear_term_le_fourth_pow)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have hTowerStep := SieveParams.IndexSize.scaleParameters_mono hx hBaseLe hS.scale9
  have hThetaPowLeT5 : Θ ^ baseConst ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hBaseLe) hPowLeExp
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this hLogThetaNonneg
    linarith
  obtain ⟨hBalance, hValid, hOutput⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps hTowerStep (Nat.zero_le _) hS.prime_power_scale_of_bounds hHundredLeTheta
    hThetaPowLeT5 hS.hInvEtaLeTheta hi₀' hS.hKTwoEq
  obtain ⟨hst, hBetaRange, h1b, hsupp⟩ := BandProfile2.band_profile_properties hS.hh hS.hη hS.eta_le_one_div_fifty hS.mLeN i₀ logTwoSteps hS.hKTwoEq
  have hOneLeBeta : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β := (one_le_pow₀ hOneLeT2).trans hValid.2.2.1
  have hBetaLeH : (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have hOneLeH : (1 : ℝ) ≤ h := hOneLeBeta.trans hBetaLeH
  have hScaleLower : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
    exact h7.trans (sc.bounded2 P hP).2
  have hYPos : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) hScaleLower
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le hYPos]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hScaleLower
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hOneLeLogY (Nat.cast_nonneg sc.n)
    linarith [hS.hNLogYLeTheta]
  have hLogHLeTheta : Real.log h ≤ Θ := by
    have hLeMulT : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) hOneLeT2
    exact (Real.log_le_log hS.hh hLeMulT).trans hS.hLogHTLeTheta
  have hLogTNonneg5 : Real.log sc.T ≤ Θ := by
    have hLeMulT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos4.le hOneLeH
    exact (Real.log_le_log hTPos4 hLeMulT).trans hS.hLogHTLeTheta
  have hHeightLe : ZeroEstimates.crossEnergy sc.n (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) (Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) ≤ sc.T := by
    have hOneLeThreeH : (1 : ℝ) ≤ 3 * h := by linarith
    refine (ZeroEstimates.crossEnergy_le_log_Y hst.1 h1b hOneLeThreeH fun j μ hSupp =>
      ⟨lt_of_le_of_lt hOneLeBeta (hsupp j μ hSupp).1, (hsupp j μ hSupp).2⟩).trans ?_
    have hLogThreeH : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have hLogThree : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hLogThreeHNonneg : 0 ≤ Real.log (3 * h) := Real.log_nonneg hOneLeThreeH
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul hNLeTheta (by rw [hLogThreeH]; linarith) hLogThreeHNonneg hThetaPos.le
      _ ≤ Θ ^ 3 := theta_mul_add_two_le_cube hHundredLeTheta
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta (by omega)
      _ ≤ sc.T := hPowLeExp
  have hScaledLe11 : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (linear_theta_le_pow hHundredLeTheta cF).trans (theta_pow_le_root_T hOneLeTheta hTPos4 (by omega) hPowLeExp)
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT2 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, hADef⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨heightBound, hHeightDef⟩ : ∃ heightBound : ℝ, heightBound = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hADef]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT2
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have hmLeTheta : (m : ℝ) ≤ Θ := hS.hmLeTheta2
  have hLogALe3 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := hADef ▸ log_modulus_le hTPos4 he hmLeTheta hLogTNonneg5
  have hLogBLe : Real.log heightBound ≤ ((cF : ℝ) + 1) * Θ := by
    rw [hHeightDef, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.hNLogYLeTheta
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.hLogHTLeTheta (Nat.cast_nonneg _)
    linarith
  have heEstimate2 : 1 ≤ max A heightBound := hA1.trans (le_max_left _ _)
  have hQNonneg2 : 0 < ⌈max A heightBound⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos heEstimate2)
  have hCeilNeZero : NeZero ⌈max A heightBound⌉₊ := ⟨hQNonneg2.ne'⟩
  have hLogCeilBound : Real.log ⌈max A heightBound⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    log_ceil_max_le_half hA1 hHundredLeTheta hLogALe3 hLogBLe hScaledLe11
  refine ⟨hHeightLe, ⌈max A heightBound⌉₊, hCeilNeZero, ?_, hLogCeilBound, ?_⟩
  · rw [← hADef]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have hOneLeBetaT : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T := by nlinarith
    have hBetaTPowLeG3 : ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ hOneLeBetaT (le_max_left cF C)).trans hOutput
    have hCeilBound : sc.Y ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ^ cF ≤ ⌈max A heightBound⌉₊ := by
      refine le_trans ?_ ((le_max_right A heightBound).trans (Nat.le_ceil _))
      rw [hHeightDef]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hBetaLeH hTPos4.le) cF) (by positivity)
    exact hF w sc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty i₀ logTwoSteps) (ZeroEstimates.WideScale.wide_scale_parameters_antitone   hValid (le_max_left cF C))
      hBetaTPowLeG3 hS.scale9.eEq hBalance.1.2 _ _ hst hBetaRange h1b hCeilBound
      (hLogCeilBound.trans (le_trans (by linarith [Real.rpow_nonneg hTPos4.le (1 / 1000 : ℝ)])    hTRootLeT))

end ZetaTheory.Base.ModulusSelection4
