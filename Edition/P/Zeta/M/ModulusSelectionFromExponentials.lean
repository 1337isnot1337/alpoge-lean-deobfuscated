/- Reading edition
Proves elementary exponential bounds such as Tᵏ ≤ exp(kΘ) and 4ᵏ ≤ e²ᵏ, then uses ceilings
of exponentials to choose moduli with prescribed logarithmic windows and nonempty
averaged-excess sections.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightProfileSupportBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusSelection6

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def modulusSelection : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {q₁ smallModulus q₂ : ℕ} [NeZero q₁] [NeZero smallModulus] [NeZero q₂],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ smallModulus → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q modulus11 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < modulus11 ∧
      4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus11 ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * smallModulus ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      radius3 ≤ Real.log modulus11 ∧ Real.log modulus11 + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log modulus11 ≤ US ∧
      2 * Real.log modulus11 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log smallModulus ∧ radius3 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      radius3 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero modulus11], Nonempty (∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus11 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))

private theorem pow_le_exp_mul_of_log_le {T Θ : ℝ} (hT : 1 ≤ T) (hLogTLe : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLogTLe k.cast_nonneg)

private theorem ceil_exp_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem ten_mul_pow_le_mul_of_exp_le {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (hLogTLe : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (hHLeExp : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (hThetaLeU : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have hLNonneg5 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hThetaNonneg15 : 0 ≤ Θ := le_trans hLNonneg5 hLogTLe
  have hT' := pow_le_exp_mul_of_log_le hT hLogTLe 2
  have hPowerLowerBound : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh hHLeExp
  have hQNonneg : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ hQNonneg

private theorem four_pow_le_exp_two_mul (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem tower_product_le_exp_eight_mul {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (hLogTLe : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hThetaLeU : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (hQNonneg : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := four_pow_le_exp_two_mul r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := pow_le_exp_mul_of_log_le hT hLogTLe 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem height_product_le_exp_six_mul {T u Θ h Q : ℝ} (hT : 1 ≤ T) (hLogTLe : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hThetaLeU : 100 * Θ ≤ u) (hHLeExp : h ≤ Real.exp u) (hQNonneg : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := pow_le_exp_mul_of_log_le hT hLogTLe 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem exists_moduli_with_scale_bounds {T u Θ h τ Y z U US radius3 zc C' : ℝ} {n r' q₁ smallModulus q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (hThetaLeU : 100 * Θ ≤ u) (hLogTLe : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (hRadiusLe3 : radius3 ≤ u) (hLogHLe3 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (huFourth : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (hQ1Lower : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * smallModulus ≤ q₁) (hQTwoBound2 : (q₂ : ℝ) * T ^ 10 ≤ smallModulus)
    (hZcLeLogQTwo : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (hLogQOneLe2 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q modulus11 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < modulus11 ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ modulus11 ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * smallModulus ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      radius3 ≤ Real.log modulus11 ∧ Real.log modulus11 + Real.log h + 40 * Real.log T ≤ US ∧ Real.log modulus11 ≤ US ∧
      2 * Real.log modulus11 ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log smallModulus ∧ radius3 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      radius3 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have hLNonneg5 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hOneLeQOne3 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hZNonneg : 0 ≤ z := le_trans (Real.log_nonneg hOneLeQOne3) hLogQOneLe2
  have hThetaNonneg15 : 0 ≤ Θ := le_trans hZNonneg hz
  have hOneLeTTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have hOneLeFactor : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hFactorNonneg : (0 : ℝ) ≤ smallModulus := Nat.cast_nonneg _
  have hMidLeQOne : (smallModulus : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left hFactorNonneg hOneLeFactor) hQ1Lower
  have hQOneLeExpZ : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr hLogQOneLe2
  have hOneLeQTwo : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have hQTwoLeMid : (q₂ : ℝ) ≤ smallModulus := le_trans (le_mul_of_one_le_right (by linarith) hOneLeTTen) hQTwoBound2
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have hHLeExp : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ hLogHLe3
  obtain ⟨pVal, hExpThreeLeCeil, hPCeilAux, hPLower6, hPUpper3⟩ := ceil_exp_bounds (x := 3 * u) (by linarith)
  obtain ⟨hQNonneg, hExpSixLeCeil, hQCeilAux, hQLower7, hQUpper3⟩ := ceil_exp_bounds (x := 6 * u) (by linarith)
  obtain ⟨aVal, hExpEightLeCeil, hACeilAux, hALower2, hAUpper3⟩ := ceil_exp_bounds (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have hUSqLe3 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, pVal, hQNonneg, aVal, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (tower_product_le_exp_eight_mul hT hLogTLe hu hThetaLeU hr' (Nat.cast_nonneg _) hQCeilAux) hExpEightLeCeil
  · exact le_trans (height_product_le_exp_six_mul hT hLogTLe hu hThetaLeU hHLeExp (Nat.cast_nonneg _) hPCeilAux) hExpSixLeCeil
  · have hTPowLeExpU : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (smallModulus : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans hMidLeQOne hQOneLeExpZ
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := hExpSixLeCeil
  · have hExpThreeLeCeilExpSix : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) hExpSixLeCeil
    exact ten_mul_pow_le_mul_of_exp_le hT hLogTLe hY hh hHLeExp hτ hu hThetaLeU hExpThreeLeCeilExpSix
  · exact ten_mul_pow_le_mul_of_exp_le hT hLogTLe hY hh hHLeExp hτ hu hThetaLeU hExpThreeLeCeil
  · linarith
  · have hUSqLeFour : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← huFourth]
    linarith
  · exact le_trans hZcLeLogQTwo (Real.log_le_log (by linarith) hQTwoLeMid)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans hQTwoLeMid hMidLeQOne)) hLogQOneLe2
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ smallModulus := hQTwoBound2
      _ ≤ Real.exp z := le_trans hMidLeQOne hQOneLeExpZ
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := hExpThreeLeCeil

theorem modulusSelection_holds : modulusSelection := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc q₁ smallModulus q₂ _ _ _ hN hR hQ1Lower hQTwoBound2 hZcBound hZcLeLogQTwo hLogQOneLe2
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTLe : Real.log sc.T ≤ Θ := hR.env.log_square_le_of_size
  have hHundredLeLogT : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.prime_power_scale_of_bounds.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := le_trans hHundredLeLogT hLogTLe
  have hThetaNonneg15 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with huDef
  have hThetaFourthLeU : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.powerBound2
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg15]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hThetaSqLeFourth : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg hThetaNonneg15 (sub_nonneg.mpr hHundredLeTheta)]
  have hHundredLeU : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [huDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have huFourth : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [huDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hR.env.threshold_le_half
  have hHPos : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have hCLeMaxCeil : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have hMaxMulLogTLeLogH : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.threshold_le_half
    have hLNonneg5 : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.log_h_le_log_mul]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.one_le_n; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.secondUpperBound
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.hULower8
  have hRadiusLe3 : radius3 ≤ u := le_trans hR.hLeThetaSq (by linarith)
  obtain ⟨Q₂, Q, modulus11, hQ₂, hQ, hQLeAux, h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound, hGrowth, hPowerLowerBound, hEleven, h12, h13, hFour, hPowLe⟩ :=
    exists_moduli_with_scale_bounds (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') hOneLeT (by linarith) (by nlinarith) hLogTLe hR.hSizeLeTheta hR.valLeOne hRadiusLe3
      (le_trans hR.log_h_le_log_mul (by rw [huDef])) hHPos hR.env.hLowScale hY hC hU hR.hUAddLogLeUS huFourth
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) hQ1Lower hQTwoBound2 hZcLeLogQTwo (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) hLogQOneLe2
  refine ⟨Q₂, Q, modulus11, hQ₂, hQ, hQLeAux, h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound, hGrowth, hPowerLowerBound, hEleven, h12, h13, hFour, hPowLe, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.exists_good_modulus (averagedExcessFamily (β := β) h η k₀ x)
    (withinBounds_averagedWeight hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 modulus11 hDepthExpLower hAuxBound)⟩

end ZetaTheory.SieveParams.ModulusSelection6
