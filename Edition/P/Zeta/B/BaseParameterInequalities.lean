/- Reading edition
Defines the base regime linking T, h, Y, the scale bound, Θ, η, s, c, K and n by
explicit inequalities, then derives positivity, logarithmic comparisons, power bounds
and estimates against √η. Two names mislead: log_square_le_of_size compares log T with
log (h * T) and involves no square, and the field hSymm bounds n * log Y by the scale
bound and states no symmetry.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3

structure Base (T h Y scaleBound Θ η s c K : ℝ) (n : ℕ) : Prop where
  hundred_le_T : 100 ≤ T
  hSDef2 : s = T ^ (1 / 100000 : ℝ)
  hPowLeH : T ^ 100 ≤ h
  hScaledLe9 : h * T ≤ Y
  hScaleLower5 : 100 ≤ scaleBound
  hScaleBoundLeTheta : scaleBound ≤ Θ
  hThetaPowLeS : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  hSymm : n * Real.log Y ≤ scaleBound
  hCLarge4 : 4 * K ^ 2 + 100 ≤ c
  hOneLeK9 : 1 ≤ K
  hNBound5 : 2 ≤ n
  etaPos : 0 < η
  hEtaScaleBound : η * scaleBound ^ 100 ≤ 1
  hInvSqrtTLeEta : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y scaleBound Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y scaleBound Θ η s c K n)
include b

theorem T_pos : 0 < T := by linarith [b.hundred_le_T]

theorem one_le_h : 1 ≤ h := by
  have := b.hundred_le_T
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.hPowLeH]

theorem T_le_h : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.hundred_le_T]) (by norm_num)) b.hPowLeH

theorem one_le_log_T : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.T_pos]; linarith [Real.exp_one_lt_d9, b.hundred_le_T]

theorem mul_T_pos : 0 < h * T := mul_pos (by linarith [b.one_le_h]) b.T_pos

theorem log_square_le_of_size : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.T_pos (by nlinarith [b.one_le_h, b.hundred_le_T])

theorem log_h_le_log_mul : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.one_le_h]) (by nlinarith [b.one_le_h, b.hundred_le_T])

theorem log_mul_le_log_Y : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.mul_T_pos b.hScaledLe9

theorem K_le_c : K ≤ c := by nlinarith [b.hCLarge4, b.hOneLeK9]

theorem hundred_le_c : 100 ≤ c := by nlinarith [b.hCLarge4]

theorem c_mul_log_le_n : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.log_square_le_of_size (by linarith [b.hundred_le_c])) b.cn

theorem n_le_scale_bound : (n : ℝ) ≤ scaleBound := by
  have h1 : 1 ≤ Real.log Y := le_trans b.one_le_log_T (b.log_square_le_of_size.trans b.log_mul_le_log_Y)
  nlinarith [b.hSymm, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem log_mul_le_n : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.one_le_log_T.trans b.log_square_le_of_size
  nlinarith [b.cn, b.hundred_le_c, mul_le_mul_of_nonneg_right b.hundred_le_c (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem c_le_scale_bound : c ≤ scaleBound := by
  have h1 : 1 ≤ Real.log (h * T) := b.one_le_log_T.trans b.log_square_le_of_size
  nlinarith [b.cn, b.n_le_scale_bound, mul_le_mul_of_nonneg_left h1 (by linarith [b.hundred_le_c] : (0 : ℝ) ≤ c)]

theorem hundred_mul_log_le_n : 100 * Real.log T ≤ n := by
  nlinarith [b.c_mul_log_le_n, mul_le_mul_of_nonneg_right b.hundred_le_c (by linarith [b.one_le_log_T] : (0 : ℝ) ≤ Real.log T)]

theorem K_mul_log_le_n : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.K_le_c (by linarith [b.one_le_log_T])) b.c_mul_log_le_n

theorem log_T_le_scaleBound : Real.log T ≤ scaleBound := by nlinarith [b.hundred_mul_log_le_n, b.n_le_scale_bound, b.one_le_log_T]

theorem log_mul_le_scaleBound : Real.log (h * T) ≤ scaleBound := b.log_mul_le_n.trans b.n_le_scale_bound

theorem hundred_le_Theta : 100 ≤ Θ := le_trans b.hScaleLower5 b.hScaleBoundLeTheta

theorem Theta_pow_le_s {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.hundred_le_Theta]) hk) b.hThetaPowLeS

theorem hundred_le_s : 100 ≤ s := le_trans b.hundred_le_Theta ((pow_one Θ).symm.le.trans (b.Theta_pow_le_s (by norm_num)))

theorem s_pow_eq_T_rpow (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.hSDef2, ← Real.rpow_natCast, ← Real.rpow_mul b.T_pos.le, mul_comm]

theorem hundred_mul_s_le_pow {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.hundred_le_s
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem s_le_pow {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.hundred_le_s]) (by omega)

theorem T_eq_s_pow : T = s ^ 100000 := by rw [b.s_pow_eq_T_rpow]; norm_num

theorem s_le_T : s ≤ T := by rw [b.T_eq_s_pow]; exact b.s_le_pow (by norm_num)

theorem pow_le_two_pow_of_log_bound {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.T_pos a) (by positivity), Real.log_rpow b.T_pos,
    Real.log_pow]
  exact ha

theorem T_pow_le_two_pow {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.pow_le_two_pow_of_log_bound ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.c_mul_log_le_n, mul_le_mul_of_nonneg_right hk (by linarith [b.one_le_log_T] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y scaleBound Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y scaleBound Θ η s c K n)
include b

theorem K_le_Theta : K ≤ Θ := b.K_le_c.trans (b.c_le_scale_bound.trans b.hScaleBoundLeTheta)

theorem rpow_neg_half_eq_inv : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.T_pos.le, b.s_pow_eq_T_rpow]; norm_num

theorem inv_s_pow_le_sqrt_eta : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.hInvSqrtTLeEta
    rw [b.rpow_neg_half_eq_inv] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.hundred_le_s; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem eta_le_one2 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ scaleBound ^ 100 := one_le_pow₀ (by linarith [b.hScaleLower5])
  nlinarith [b.hEtaScaleBound, b.etaPos]

theorem eta_le_sqrt_eta : η ≤ Real.sqrt η := by
  have h := b.eta_le_one2
  have h0 := b.etaPos
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem mul_rpow_neg_half_le {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.rpow_neg_half_eq_inv]
  have hs := b.hundred_le_s
  have hΘ := b.hundred_le_Theta
  have hK := b.K_le_Theta
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.hOneLeK9]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.Theta_pow_le_s (by norm_num)
      _ ≤ s ^ 25000 := b.s_le_pow (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.inv_s_pow_le_sqrt_eta
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem K_eta_scale_le : K * η * scaleBound ≤ Real.sqrt η / 100 := by
  have h0 := b.etaPos
  have hHundredLeScaleBound := b.hScaleLower5
  have hK : K ≤ scaleBound := b.K_le_c.trans b.c_le_scale_bound
  have hq : Real.sqrt η * scaleBound ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * scaleBound ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.hEtaScaleBound
    nlinarith [sq_nonneg (Real.sqrt η * scaleBound ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < scaleBound) 50]
  have h3 : 100 * K * scaleBound ≤ scaleBound ^ 50 := by
    calc 100 * K * scaleBound ≤ scaleBound * scaleBound * scaleBound := by
          have hK0 : 0 ≤ K := by linarith [b.hOneLeK9]
          nlinarith [mul_le_mul hHundredLeScaleBound hK (by linarith) (by linarith)]
      _ = scaleBound ^ 3 := by ring
      _ ≤ scaleBound ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * scaleBound * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * scaleBound = (100 * K * scaleBound * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * scaleBound) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem K_mul_le_sqrt_eta {errScale e : ℝ} (hThetaPowMulLeEta : Θ ^ 100 * errScale ≤ η) (he : e ≤ errScale) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.K_le_Theta
  have hΘ := b.hundred_le_Theta
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.hOneLeK9]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * errScale := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := hThetaPowMulLeEta
  linarith [b.eta_le_sqrt_eta]

theorem inv_T_le_rpow_neg_half : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.hundred_le_T]) (by norm_num)

end Base

end ZetaTheory.SieveParams.Sieve.ParameterRegime3
