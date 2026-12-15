/- Reading edition
Defines explicit numeric constants, thresholds, and the admissibility predicate for the
base parameter regime, and derives basic monotonicity, positivity, and logarithmic bounds
on x, T, Θ, h, n, ε, and κ.
-/

module
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.P.PathApproximationStability

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.ParameterRegime4

open ZeroEstimates ZetaTheory

def to_exp_poly (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def logSumCoeff (C₀ xValue : ℝ) : ℝ := |xValue| + 4 * C₀ + 19

def normCoeff (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def logRatioCoeff (C₀ C ϑ B : ℝ) : ℝ := 10 * (normCoeff C₀ C + C + 1) * (|B| / ϑ + 1)

def combinedCoeff (C₀ C xValue : ℝ) : ℝ := C * logSumCoeff C₀ xValue + 1 + normCoeff C₀ C ^ 2

def scaleExp (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + to_exp_poly C₀ + 5)

def nThreshold (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * logRatioCoeff C₀ C ϑ B ^ 2))

def xThreshold3 (C₀ C xValue ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (nThreshold C₀ C ϑ B ^ (1 / ϑ)) (4 * C * logSumCoeff C₀ xValue * 10 ^ 9)))

theorem scaleExp_ge_bounds (C₀ : ℝ) (K : ℕ) : 2500 ≤ scaleExp C₀ K ∧ 2 * K + 2 + to_exp_poly C₀ ≤ scaleExp C₀ K := by
  unfold scaleExp to_exp_poly; constructor <;> omega

theorem combinedCoeff_pos {C₀ C xValue : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < combinedCoeff C₀ C xValue := by
  have h3 : 0 < logSumCoeff C₀ xValue := by unfold logSumCoeff; have := abs_nonneg xValue; linarith
  have := mul_pos hC h3
  unfold combinedCoeff; nlinarith [sq_nonneg (normCoeff C₀ C)]

structure ScaleParameterBounds3 (C₀ C xValue ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : InfiniteDepthScaling) (h ε Θ : ℝ) (n κ tetrahedralNumber N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  hTheta13 : 0 < ϑ
  hXPowNine : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * logSumCoeff C₀ xValue * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  hTwoCLeN : 2 * C ≤ n
  hFourCoeffSqLeN : 4 * logRatioCoeff C₀ C ϑ B ^ 2 ≤ n
  hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce (scaleExp C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  hTheta17 : x ≤ Θ
  hThetaPowLeT8 : Θ ^ scaleExp C₀ K ≤ sc.T
  hLogFormLe : Real.log tetrahedralNumber ≤ xValue * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  hNLeThetaPow : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem scale_parameter_bounds_of_large_x {C₀ C xValue ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : InfiniteDepthScaling} {h ε Θ : ℝ} {n κ tetrahedralNumber N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (hTheta13 : 0 < ϑ) (hx : xThreshold3 C₀ C xValue ϑ B ≤ x)
    (hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce (scaleExp C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (hTheta17 : x ≤ Θ)
    (hThetaPowLeT8 : Θ ^ scaleExp C₀ K ≤ sc.T) (hLogFormLe : Real.log tetrahedralNumber ≤ xValue * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (hNLeThetaPow : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    ScaleParameterBounds3 C₀ C xValue ϑ B K ce x sc h ε Θ n κ tetrahedralNumber N := by
  have hBillionLeX : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : nThreshold C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hScaledBillionLeX : 4 * C * logSumCoeff C₀ xValue * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hThresholdNonneg : 0 ≤ nThreshold C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have hThresholdLeN : nThreshold C₀ C ϑ B ≤ n := by
    have h1 : (nThreshold C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hThresholdNonneg _) hx3 hTheta13.le
    rw [← Real.rpow_mul hThresholdNonneg, one_div, inv_mul_cancel₀ hTheta13.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have hCAddOneNonneg : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hCAddOneNonneg _) hx2 (by norm_num)
    rwa [← Real.rpow_mul hCAddOneNonneg, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, hTheta13, hBillionLeX, hxC, hScaledBillionLeX, le_trans (le_max_left _ _) hThresholdLeN,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hThresholdLeN,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hThresholdLeN, hS, hε, hκ, hxn, hnx, hTheta17, hThetaPowLeT8,
    hLogFormLe, hN1, hN2, hNLeThetaPow⟩

namespace ScaleParameterBounds3

variable {C₀ C xValue ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : InfiniteDepthScaling} {h ε Θ : ℝ} {n κ tetrahedralNumber N : ℕ}
  (H : ScaleParameterBounds3 C₀ C xValue ϑ B K ce x sc h ε Θ n κ tetrahedralNumber N)
include H

theorem one_le_x : 1 ≤ x := le_trans (by norm_num) H.hXPowNine

theorem x_le_T : x ≤ sc.T :=
  (le_self_pow₀ H.one_le_x (by have := (scaleExp_ge_bounds C₀ K).1; omega)).trans H.hS.hundred_le_T

theorem ten_pow_nine_le_T : 10 ^ 9 ≤ sc.T := H.hXPowNine.trans H.x_le_T

theorem one_le_T : 1 ≤ sc.T := le_trans (by norm_num) H.ten_pow_nine_le_T

theorem one_le_theta : 1 ≤ Θ := H.one_le_x.trans H.hTheta17

theorem one_le_h : 1 ≤ h := (one_le_pow₀ H.one_le_T).trans H.hS.hPowLeH

theorem hNPos5 : (0 : ℝ) < n := by linarith [H.hn3]

theorem one_le_n : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem n_le_x : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.one_le_x (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem one_le_log_n : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem log_n_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.hNPos5]

theorem one_le_cast_N : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem low_digit_sum_nonneg2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg (by linarith [H.one_le_T]) _

theorem low_digit_sum_le_one : PrimePowerApproximation.lowDigitSum sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.one_le_T (by norm_num)

theorem log_T_le_ratio_log_n : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.one_le_T
  have hPrimeSetNonempty : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | hPrimeSetNonempty
    · have h1 := sc.ω.weightSum3
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact hPrimeSetNonempty
  obtain ⟨P, hP⟩ := hPrimeSetNonempty
  have hLoLeY : sc.lo ≤ sc.Y := (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.one_le_h hT
  have h2 : Real.log ((h * sc.T) ^ scaleExp C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.lamLower.trans hLoLeY)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.one_le_h)
  have hc : (1 : ℝ) ≤ scaleExp C₀ K := by
    have := (scaleExp_ge_bounds C₀ K).1
    exact_mod_cast (show 1 ≤ scaleExp C₀ K by omega)
  have hLogHTLeScaled : Real.log (h * sc.T) ≤ scaleExp C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg hOneLeHT) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.hLogBound18]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.one_le_x
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.one_le_x]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.one_le_x])] at this
  have hBLogLeAbs : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have hTheta13 := H.hTheta13
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) hTheta13.le)
  linarith

theorem eps_pos2 : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.hNPos5 _

theorem eps_le_one2 : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.one_le_n (by linarith [H.hC₀])

theorem one_le_inv_eps : 1 ≤ ε⁻¹ := (one_le_inv₀ H.eps_pos2).mpr H.eps_le_one2

theorem n_rpow_neg_C0_pos : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.hNPos5 _

theorem n_rpow_neg_C0_le_one : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.one_le_n (by linarith [H.hC₀])

theorem inv_n_rpow_neg_C0_le_pow_ceil : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.hNPos5.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.one_le_n (Nat.le_ceil C₀)

theorem eps_eq_sq_div_pow : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.hNPos5
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem log_inv_eps_eq : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.hNPos5]; ring

theorem inv_eps_sq_le_kappa : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem one_le_cast_kappa : (1 : ℝ) ≤ κ := (one_le_pow₀ H.one_le_inv_eps).trans H.inv_eps_sq_le_kappa

theorem kappa_le_two_mul_inv_eps_sq : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.one_le_inv_eps; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.one_le_inv_eps
  linarith

theorem inv_eps_sq_mul_n_pow_four_le : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ to_exp_poly C₀ := by
  have hr := H.n_rpow_neg_C0_pos
  have hNRealNeZero : (n : ℝ) ≠ 0 := H.hNPos5.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.eps_eq_sq_div_pow, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.inv_n_rpow_neg_C0_le_pow_ceil
    _ = (n : ℝ) ^ to_exp_poly C₀ := by rw [to_exp_poly, ← pow_mul]; ring

theorem log_kappa_mul_n_le : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have hEpsilonAux := H.one_le_cast_kappa
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.eps_pos2.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.hNPos5) (mul_le_mul_of_nonneg_right H.kappa_le_two_mul_inv_eps_sq H.hNPos5.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.hNPos5.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.log_inv_eps_eq] at h1
  nlinarith

theorem log_sum_le_coeff_mul_n_log_n : Real.log tetrahedralNumber + n + Real.log ((κ : ℝ) * n) ≤ logSumCoeff C₀ xValue * n * Real.log n := by
  have h1 := H.log_kappa_mul_n_le
  have hl := H.one_le_log_n
  have hn := H.one_le_n
  have hLogFormLe : Real.log tetrahedralNumber ≤ |xValue| * n * Real.log n :=
    H.hLogFormLe.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self xValue) H.hNPos5.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : logSumCoeff C₀ xValue * n * Real.log n =
      |xValue| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold logSumCoeff; ring
  rw [e]; linarith

end ScaleParameterBounds3

end ZetaTheory.Base.ParameterRegime4
