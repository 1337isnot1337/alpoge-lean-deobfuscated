/- Reading edition
Proves for τ in the fundamental domain that log⁺|j(τ)| differs from 2π Im τ by at most
100, using exponential upper and lower bounds on |j|.
-/

module
public import P.Consequences.M.ModularDiscriminantExponentialBoundsPart3
public import P.Consequences.E.ExplicitEisensteinFourBoundsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma exp_hundred_ge_108000 : (108000 : ℝ) ≤ Real.exp 100 := by
  have hExpLower : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have hExpPow : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hExpPow]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) hExpLower 4

private lemma norm_j_eq_norm_E4_cube_div_disc (τ : ℍ) :
    ‖modularJ τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [modularJ, norm_div, norm_pow]

private lemma norm_j_le_exp_of_im_ge_half (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖modularJ τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := exp_div_four_le_discriminant_norm τ hτ
  rw [hinv] at hD
  have hE := norm_e_four_le_thirty τ hτ
  have hCubeLe21 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [norm_j_eq_norm_E4_cube_div_disc, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right hCubeLe21 hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right exp_hundred_ge_108000 he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma exp_le_norm_j_of_im_ge_two (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖modularJ τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discriminant_norm_le_four_mul_exp τ hτ'
  rw [hinv] at hD
  have hDiscPos : 0 < ‖ModularForm.discriminant τ‖ := by
    have := exp_div_four_le_discriminant_norm τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := norm_e_four_sub_one_le_half τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have hCubeLe21 : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have hExpGe : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) exp_hundred_ge_108000
  rw [norm_j_eq_norm_E4_cube_div_disc, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) hExpGe
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right hCubeLe21 (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) hDiscPos hD

theorem log_norm_j_near_two_pi_im : jLogGrowth := by
  intro τ hτ
  have hy := half_le_im_of_mem_fd hτ
  have hpi := Real.pi_pos
  have hPiLe := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖modularJ τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have hJLower := exp_le_norm_j_of_im_ge_two τ h2
      have hJPos : 0 < ‖modularJ τ‖ := lt_of_lt_of_le (Real.exp_pos _) hJLower
      have hLogLe72 : 2 * π * τ.im - 100 ≤ Real.log ‖modularJ τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) hJLower
      have : Real.log ‖modularJ τ‖ ≤ log⁺ ‖modularJ τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have hJBound := norm_j_le_exp_of_im_ge_half τ hy
    have hLogLe72 : Real.log ‖modularJ τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (modularJ τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 hJBound
    have : log⁺ ‖modularJ τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) hLogLe72
    linarith

end ArithmeticResults
