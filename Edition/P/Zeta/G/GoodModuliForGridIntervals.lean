/- Reading edition
Uses band approximant existence and scale estimates to establish good modulus conditions
for two grid intervals with explicit logarithmic thresholds.
-/

module
public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

namespace GoodModulusBounds

theorem isGoodModulus_mono_threshold {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc zLower : ℝ} (hz : zLower ≤ zc) (hS : HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zLower) :
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem admissibleDefect_log_exp_bounds {ce c C₀ : ℕ} {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ}
    (s : admissibleDefect ce c C₀ B x bound12 Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have hStepGe := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hStepGe
  have hThetaCube4 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have hMillionLeT : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hStepGe 3
    norm_num at h1
    linarith
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ hOneLeT).trans s.scale9.hPowLeH
  have hTwoLeLogT : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have hLogTLeLogY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hTPos4 hTY
  have hCMulLogTLeN : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos4 (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.hLogHTLeN, mul_le_mul_of_nonneg_left h1 hc0]
  have hProductLeU : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.scaleEta_pos_le_one
    have hEtaAux10 := s.etaPos
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨hThetaCube4, hh, hTwoLeLogT, hLogTLeLogY, hCMulLogTLeN, hProductLeU⟩

end GoodModulusBounds

open GoodModulusBounds

theorem exists_good_modulus_general_window (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ}
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ bound12 → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    HasUniformWeightApproximations w sc h η m k₀ (logTwoIndex η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨cF2, hF⟩ := admissibleDefect_scale_consequences 1
  obtain ⟨ceMin2, hL⟩ := WeightedStepFiberCompatibility.exists_good_modulus hH
  refine ⟨max cF2 ceMin2, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, hHeightLe32⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, hcFLe, hcSLe, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x bound12 Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨hCFirst, -, hTLe16, hHTLeLo, hLoLeY, -⟩ := hcF hx (admissibleDefect.mono hx hcFLe le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := hTLe16.trans (hHTLeLo.trans hLoLeY)
  obtain ⟨hThetaCube4, hh, hTwoLeLogT, hLogTLeLogY, hCLogTNonneg, hProductLeU⟩ := admissibleDefect_log_exp_bounds s hc3 hTY
  have hStepGe := s.step.ge
  have hScaleCondition := s.hScaleBoundLeTheta
  have hEtaAux10 := s.etaPos
  have hEtaNonneg7 : η ≠ 0 := hEtaAux10.ne'
  have hStepEta := s.step.eta
  have hEtaLe5 := s.step.scaleEta_pos_le_one
  have hThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have hThetaCube2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have hThetaLeT : Θ ≤ sc.T := by linarith
  have hTPos4 : 0 < sc.T := by linarith
  have hHundredLeT : 100 ≤ sc.T := by linarith
  have hIndexBound18 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.hNBound5
  have hnNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have hcSLeCast : (cS : ℝ) ≤ c := by exact_mod_cast hcSLe
  have hTwoLeLogY : 2 ≤ Real.log sc.Y := hTwoLeLogT.trans hLogTLeLogY
  have hcSLogLeN : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right hcSLeCast (by linarith)) hCLogTNonneg
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have hExpNegLeT : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (hScaleCondition.trans hThetaLeT)
  have hEightMulExpNegLeT : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, hCeilLtQ, hQLeTwiceCeil⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hCeilLtQ)
  have hQLeEightMulExp : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast hQLeTwiceCeil
    linarith
  have hQPos : (0 : ℝ) < q₀ := by linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoUpper2 := Real.log_two_lt_d9
  have hOneLe29 : ((logTwoIndex η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [logTwoIndex]; exact Int.ceil_lt_add_one _
  have hUpper5 : Real.log 2 / η ≤ ((logTwoIndex η : ℤ) : ℝ) := by rw [logTwoIndex]; exact Int.le_ceil _
  have hFloorMul2 : ((logTwoIndex η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right hOneLe29 hEtaAux10
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have hFloorPos : (0 : ℝ) < ((logTwoIndex η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogTwoPos hEtaAux10) hUpper5
  have hKZeroLe3 : k₀ ≤ logTwoIndex η := by
    have : (0 : ℤ) < logTwoIndex η := by exact_mod_cast hFloorPos
    omega
  have hExpBound8 : Real.exp (((logTwoIndex η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((logTwoIndex η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr hFloorMul2
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have hInvTLe : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
  have hExpLeAdjustedQ : Real.exp ((logTwoIndex η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((logTwoIndex η : ℤ) : ℝ) - k₀) * η = ((logTwoIndex η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have hExpNegNonneg : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right hExpBound8 hExpNegNonneg
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left hInvTLe hExpNegNonneg
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have hHPos : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hExpNegLeT (inv_nonneg.mpr hHPos.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.scale9.tauLower
  have hlen : ((logTwoIndex η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr hEtaAux10.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hStepEta (by linarith)
        _ = Θ ^ 2 := by ring
    have hFloorLe2 : ((logTwoIndex η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hEtaAux10.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hIndexBound18 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left hTwoLeLogY hnNonneg
    linarith
  have hULeQuarterT : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have hSqrtSixteen : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := hSqrtSixteen ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos4.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have hLogQLeLogEightMulExp : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log hQPos hQLeEightMulExp
  have hLogSumLe7 : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left hLogQLeLogEightMulExp (Nat.cast_nonneg m)) hcSLogLeN
  have hLogEightMulExpNonneg : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have hLogExpLeLogY : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) hEightMulExpNegLeT).trans hLogTLeLogY
  have hLogBound42 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' hLogEightMulExpNonneg
    have h2 := mul_le_mul_of_nonneg_left hLogExpLeLogY hnNonneg
    have h3 := mul_le_mul_of_nonneg_left hTwoLeLogY hnNonneg
    linarith
  exact ⟨isGoodModulus_mono_threshold hLogSumLe7 (hHeightLe32 c hcSLe B x w sc h η m k₀ (logTwoIndex η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.scale9 hCFirst hEtaAux10 (by linarith) hKZeroLe3 hq (hQLeEightMulExp.trans hEightMulExpNegLeT) hExpLeAdjustedQ hExpNegLeT hτ (hExpBound8.trans (by linarith)) hlen
    hm hlo hULeQuarterT), hLogBound42⟩

theorem exists_good_modulus_top_window (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ}
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    HasUniformWeightApproximations w sc h η m 0 (MatrixExpBound.topScaleIndex η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨cF2, hF⟩ := admissibleDefect_scale_consequences 1
  obtain ⟨ceMin2, hL⟩ := WeightedStepFiberCompatibility.good_modulus_of_ratio_le_four hH
  refine ⟨max cF2 ceMin2, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, hHeightLe32⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, hcFLe, hcSLe, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x bound12 Θ w sc h η M m U hx s hm hU
  obtain ⟨hCFirst, -, hTLe16, hHTLeLo, hLoLeY, -⟩ := hcF hx (admissibleDefect.mono hx hcFLe le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := hTLe16.trans (hHTLeLo.trans hLoLeY)
  obtain ⟨hThetaCube4, hh, hTwoLeLogT, hLogTLeLogY, hCLogTNonneg, hProductLeU⟩ := admissibleDefect_log_exp_bounds s hc3 hTY
  have hStepGe := s.step.ge
  have hEtaAux10 := s.etaPos
  have hEtaNonneg7 : η ≠ 0 := hEtaAux10.ne'
  have hStepEta := s.step.eta
  have hEtaLe5 := s.step.scaleEta_pos_le_one
  have hThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have hThetaCube2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have hIndexBound18 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.hNBound5
  have hnNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have hcSLeCast : (cS : ℝ) ≤ c := by exact_mod_cast hcSLe
  have hTwoLeLogY : 2 ≤ Real.log sc.Y := hTwoLeLogT.trans hLogTLeLogY
  have hcSLogLeN : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right hcSLeCast (by linarith)) hCLogTNonneg
  have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogOnePointEightLeSubOne : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hOneLe29 : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [MatrixExpBound.topScaleIndex]; exact Int.ceil_lt_add_one _
  have hUpper5 : Real.log 1.8 / η ≤ ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) := by rw [MatrixExpBound.topScaleIndex]; exact Int.le_ceil _
  have hFloorMul2 : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hOneLe29 hEtaAux10
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hFloorPos : (0 : ℝ) < ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogOnePointEightPos hEtaAux10) hUpper5
  have hKZeroLe3 : (0 : ℤ) ≤ MatrixExpBound.topScaleIndex η := by
    have : (0 : ℤ) < MatrixExpBound.topScaleIndex η := by exact_mod_cast hFloorPos
    omega
  have hExpBound8 : Real.exp (((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr hFloorMul2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have hFloorLe2 : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hEtaAux10.le) (by linarith)
    linarith
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hLogFiveLeThreeLogTwo : Real.log 5 ≤ 3 * Real.log 2 := by
    have hLogEightEq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← hLogEightEq]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLogSumLe7 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' hLogFiveNonneg
    have h2 := mul_le_mul_of_nonneg_left hLogFiveLeThreeLogTwo hnNonneg
    have h3 := mul_le_mul_of_nonneg_left hLogTwoLower.le hnNonneg
    linarith
  have hLogBound42 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left hLogTwoUpper.le hnNonneg
    have h2 := mul_le_mul_of_nonneg_left hTwoLeLogY hnNonneg
    linarith
  exact ⟨isGoodModulus_mono_threshold hLogSumLe7 (hHeightLe32 c hcSLe B x w sc h η m 0 (MatrixExpBound.topScaleIndex η)
    (3 * sc.n * Real.log sc.Y) U s.scale9 hCFirst hEtaAux10 (by linarith) hKZeroLe3
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.scale9.hLowScale)
    (hExpBound8.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right hIndexBound18 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left hTwoLeLogY hnNonneg
      linarith) hU), hLogBound42⟩

end ZetaTheory.SieveParams.Sieve
