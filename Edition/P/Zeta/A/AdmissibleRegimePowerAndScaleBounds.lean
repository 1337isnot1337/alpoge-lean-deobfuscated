/- Reading edition
Proves power-tower and scale comparison bounds in an admissible parameter regime,
including an approximation-regime check, powers of Θ and N against fractional powers of T,
and T⁵ log(hT²) ≤ h.
-/

module
public import P.Zeta.A.AdmissibleParameterRegimeAndBasics

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.ParameterRegime4.ScaleParameterBounds3

open ZeroEstimates ZetaTheory

variable {C₀ C xValue ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : InfiniteDepthScaling} {h ε Θ : ℝ} {n κ tetrahedralNumber N : ℕ}
  (H : ScaleParameterBounds3 C₀ C xValue ϑ B K ce x sc h ε Θ n κ tetrahedralNumber N)
include H

theorem approxRegime_h_T_sq : TransferCertificate.ApproxRegime (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.one_le_T
  have hTBound := H.ten_pow_nine_le_T
  have hh := H.one_le_h
  have hc := (scaleExp_ge_bounds C₀ K).1
  have hTSixLeH : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  have hTLeSq : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hTPowLower4 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, hTBound, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right hTSixLeH (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ scaleExp C₀ K := pow_le_pow_right₀ hOneLeHT (by omega)
      _ ≤ sc.ω.Λ := H.hS.lambdaLe

theorem theta_pow_le_T {m : ℕ} (hm : m ≤ scaleExp C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.one_le_theta hm).trans H.hThetaPowLeT8

theorem theta_pow_le_T2 : Θ ^ K ≤ sc.T := H.theta_pow_le_T (by have := (scaleExp_ge_bounds C₀ K).2; omega)

theorem N_le_T : (N : ℝ) ≤ sc.T := H.hNLeThetaPow.trans (H.theta_pow_le_T (by have := (scaleExp_ge_bounds C₀ K).2; omega))

theorem theta_pow_le_T_rpow_inv_hundred : Θ ^ (2 * K + to_exp_poly C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.one_le_theta
  have h0 : 0 ≤ Θ ^ (2 * K + to_exp_poly C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + to_exp_poly C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.hThetaPowLeT8
  calc Θ ^ (2 * K + to_exp_poly C₀ + 5) = ((Θ ^ (2 * K + to_exp_poly C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem N_mul_two_le_T_rpow_inv_hundred : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.one_le_theta
  have hTwoLeTheta : 2 ≤ Θ := by linarith [H.hXPowNine, H.hTheta17]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.hNLeThetaPow hTwoLeTheta (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + to_exp_poly C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.theta_pow_le_T_rpow_inv_hundred

theorem N_mul_zero_le_T_rpow_neg_half : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.one_le_T]) _

theorem theta_rpow_neg_max_le_x_rpow_neg (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.one_le_x
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.hTheta17 (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem weighted_log_term_le_h_T_sq_div : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.one_le_n
  have hh := H.one_le_h
  have hhNonneg2 : (0 : ℝ) ≤ h := by linarith
  have hk := H.one_le_cast_kappa
  have hC := H.hC
  have hΘ := H.one_le_theta
  have h3 : 0 < logSumCoeff C₀ xValue := by unfold logSumCoeff; have := abs_nonneg xValue; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hhNonneg2) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (logSumCoeff C₀ xValue * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.log_sum_le_coeff_mul_n_log_n.trans (mul_le_mul_of_nonneg_left H.log_n_le_n (mul_pos h3 H.hNPos5).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * logSumCoeff C₀ xValue * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) hhNonneg2) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (logSumCoeff C₀ xValue * n * n)) ≤
      4 * C * logSumCoeff C₀ xValue * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (logSumCoeff C₀ xValue * n * n))
        = C * logSumCoeff C₀ xValue * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * logSumCoeff C₀ xValue * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.kappa_le_two_mul_inv_eps_sq hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * logSumCoeff C₀ xValue * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have hnPowLeThetaPow : (n : ℝ) ^ to_exp_poly C₀ ≤ Θ ^ to_exp_poly C₀ :=
    pow_le_pow_left₀ (by positivity) (H.n_le_x.trans H.hTheta17) _
  have hProdLeThetaPow : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + to_exp_poly C₀) := by
    rw [pow_add]
    exact mul_le_mul H.hNLeThetaPow (H.inv_eps_sq_mul_n_pow_four_le.trans hnPowLeThetaPow) (by positivity) (by positivity)
  have hxK : 4 * C * logSumCoeff C₀ xValue * 10 ^ 9 ≤ Θ := H.hxK.trans H.hTheta17
  have hThetaPowLeT : Θ ^ (2 * K + 1 + to_exp_poly C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.theta_pow_le_T (by have := (scaleExp_ge_bounds C₀ K).2; omega)
  have hT := H.one_le_T
  have hTLeSq : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + to_exp_poly C₀) := by positivity
  have hQ : 0 ≤ 4 * C * logSumCoeff C₀ xValue * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have hMainTermLe : 4 * C * logSumCoeff C₀ xValue * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * logSumCoeff C₀ xValue * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * logSumCoeff C₀ xValue * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + to_exp_poly C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hProdLeThetaPow hxK hQ hq) hhNonneg2
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (hThetaPowLeT.trans hTLeSq) hhNonneg2
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans hMainTermLe

theorem T_pow_five_mul_log_le_h : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.one_le_T
  have hh := H.one_le_h
  have hhNonneg2 : (0 : ℝ) ≤ h := by linarith
  have hc := (scaleExp_ge_bounds C₀ K).1
  have hTPowLeH : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  obtain ⟨s, hs0, hsPowEqH⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hhNonneg2 _, Real.rpow_inv_natCast_pow hhNonneg2 (by norm_num)⟩
  have hTPowLeS : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [hsPowEqH, ← pow_mul]; exact hTPowLeH
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have hTPowLower4 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans hTPowLeS
  have hLogHTSqLe : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left hTPowLower4 hhNonneg2
        _ = s ^ 8 := by rw [← hsPowEqH]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have hTPowNonneg : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have hEightTPowLe : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.ten_pow_nine_le_T
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) hTPowNonneg
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) hTPowLeS 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left hLogHTSqLe hTPowNonneg
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right hEightTPowLe hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← hsPowEqH]; ring

end ZetaTheory.Base.ParameterRegime4.ScaleParameterBounds3
