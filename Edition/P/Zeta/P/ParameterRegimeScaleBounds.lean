/- Reading edition
Within the base parameter regime, expresses fractional powers of T via s and derives
comparison bounds among U, z, log T, n, ρ and the defect needed for later estimates.
-/

module
public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3
namespace Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem rpow_thousandth_eq_pow : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.s_pow_eq_T_rpow]; norm_num
theorem rpow_two_thousandth_eq_pow : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.s_pow_eq_T_rpow]; norm_num
theorem rpow_four_thousandth_eq_pow : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.s_pow_eq_T_rpow]; norm_num

theorem width_params_exist {U z M' : ℝ} (hUnitNondegenerate : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (hUUpper3 : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ bound12) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ bound12 ^ 2 := by
  rw [b.rpow_thousandth_eq_pow] at hUnitNondegenerate hUUpper3 ⊢
  rw [b.rpow_two_thousandth_eq_pow, b.rpow_four_thousandth_eq_pow, ← b.hSDef2]
  have hBasic := b.hSymm
  have hL := b.log_T_le_scaleBound
  have hScaleLow := b.hScaleLower5
  have hScaleLeTheta := b.hScaleBoundLeTheta
  have hThetaSqLe : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have hThetaOne : Θ ^ 1 ≤ s := b.Theta_pow_le_s (by norm_num)
  have hs := b.hundred_le_s
  have hSLePowFifty : s ≤ s ^ 50 := b.s_le_pow (by norm_num)
  have hSLePowTwentyFive : s ≤ s ^ 25 := b.s_le_pow (by norm_num)
  have hPowHundredSplit2 : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have hPowHundredSplit : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have hHundredSLe : 100 * s ≤ s ^ 75 := b.hundred_mul_s_le_pow (by norm_num)
  have hPowFiftyLower : 100 * s ≤ s ^ 50 := b.hundred_mul_s_le_pow (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ bound12 := b.log_h_le_log_mul.trans b.log_mul_le_scaleBound
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [hPowHundredSplit2]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [hPowHundredSplit]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem scaled_sqrt_and_rho_bounds {R o rr r M z baseConst5 ρ : ℝ} (hSizePos2 : 0 ≤ R) (hRLeTheta : R ≤ Θ) (hONonneg : 0 ≤ o) (hoLeOne : o ≤ 1) (hRrNonneg3 : 0 ≤ rr)
    (hRrLeScale : rr ≤ bound12) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (hMLeTheta : M ≤ Θ) (hZNonneg6 : 0 ≤ z) (hz : z ≤ bound12)
    (hAbsLeK : |baseConst5| ≤ K) (hρ : ρ = rr + 2 * r) :
    baseConst5 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + baseConst5 * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      baseConst5 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have hScaleLow := b.hScaleLower5
  have hScaleLeTheta := b.hScaleBoundLeTheta
  have hΘ := b.hundred_le_Theta
  have hL := b.log_T_le_scaleBound
  have hBData := b.one_le_log_T
  have hn := b.n_le_scale_bound
  have hK := b.hOneLeK9
  have hBundleFact := b.K_le_Theta
  have hSqrtLe : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) hZNonneg6]
  have hSqrtLeR : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hMzLe : M * z ≤ Θ * Θ := mul_le_mul hMLeTheta (hz.trans hScaleLeTheta) hZNonneg6 (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (hSqrtLe.trans (by linarith)) (hL.trans hScaleLeTheta) (by linarith) (by positivity)
    nlinarith
  have hSqrtProdNonneg : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (hSqrtLeR.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have hRrSuccLe : rr + 1 ≤ 2 * Θ := by linarith
  have hOneLeRho7 : 1 ≤ ρ := by rw [hρ]; linarith
  have hRhoLe : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ bound12 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP hRrSuccLe (by linarith) (by positivity)
  have hLeK : baseConst5 ≤ K := (le_abs_self baseConst5).trans hAbsLeK
  refine ⟨?_, ?_, hOneLeRho7, hRhoLe⟩
  · have e1 : baseConst5 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + baseConst5 * Real.sqrt (rr + 1) * (o + 1) =
        baseConst5 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc baseConst5 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right hLeK h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : baseConst5 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        baseConst5 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have hThetaPowLe11 : Θ ^ 7 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_le_T
    calc baseConst5 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right hLeK h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := hThetaPowLe11

theorem eventually_ceil_mul_lambda_le {A ρ : ℝ} (hOneLeRho7 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.one_le_h
  have hK := b.hOneLeK9
  have hBundleFact := b.K_le_Theta
  have hΘ := b.hundred_le_Theta
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with hASign | hASign
    · rw [Nat.ceil_eq_zero.mpr hASign]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one hASign.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_le_T
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have hPowSevenSplit : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have hThetaPowLe11 : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem rho_sq_mul_defect_le {ρ rr D : ℝ} (hOneLeRho7 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hRrNonneg3 : 0 ≤ rr) (hRrLeScale : rr ≤ bound12) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.hundred_le_Theta
  have hScaleLeTheta := b.hScaleBoundLeTheta
  have hh := b.one_le_h
  have hRrSuccLe : rr + 1 ≤ 2 * Θ := by linarith [b.hScaleLower5]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have hThetaTenLe : Θ ^ 10 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_le_T
  have hThetaPowLe11 : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul hThetaTenLe hThetaTenLe (by positivity) (by linarith [b.hundred_le_T])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem scale_add_log_two_le_rpow {z : ℝ} (hz : z ≤ bound12) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.rpow_thousandth_eq_pow]
  have hn := b.n_le_scale_bound
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.hundred_le_Theta
  have hScaleLeTheta := b.hScaleBoundLeTheta
  have h2 : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have hSLePowHundred : s ≤ s ^ 100 := b.s_le_pow (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * bound12 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem rpow_le_two_pow_of_abs_le {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.pow_le_two_pow_of_log_bound ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hTwoNLe : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.one_le_log_T])
  have h2 := mul_le_mul hTwoNLe hl (by norm_num) (by positivity)
  linarith [b.K_mul_log_le_n]

theorem mul_le_rpow_thousandth {M' z : ℝ} (hMNonzero : 0 ≤ M') (hM' : M' ≤ Θ) (hZNonneg6 : 0 ≤ z) (hz : z ≤ bound12) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.rpow_thousandth_eq_pow, b.rpow_two_thousandth_eq_pow]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.hScaleBoundLeTheta) hZNonneg6 (by linarith [b.hundred_le_Theta])
  have h2 : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.s_le_pow (k := 100) (by norm_num)], by nlinarith [b.s_le_pow (k := 50) (by norm_num)]⟩

end Base

end ZetaTheory.SieveParams.Sieve.ParameterRegime3
