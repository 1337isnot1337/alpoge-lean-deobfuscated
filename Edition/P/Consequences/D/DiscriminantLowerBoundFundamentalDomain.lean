/- Reading edition
Bounds the modular discriminant using the eta product and E4 near the cusp, then combines
these estimates on the fundamental domain to prove an explicit lower bound for a
logarithmic norm.
-/

module

public import P.Consequences.S.SplitCartanThetaAndHeightCriteria
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Modular

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane ModularForm Real
open scoped MatrixGroups

private lemma norm_exp_two_pi_i (z : ℍ) :
    ‖Complex.exp (2 * π * Complex.I * z)‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma eta_product_norm_bounds2 (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    Real.exp (-(3 * Real.exp (-2 * π * z.im))) ≤ ‖∏' n, (1 - eta_q n (z : ℂ))‖ ∧
      ‖∏' n, (1 - eta_q n (z : ℂ))‖ ≤ Real.exp (3 * Real.exp (-2 * π * z.im)) := by
  set r := Real.exp (-2 * π * z.im) with hrDef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hnorm : ∀ n, ‖eta_q n (z : ℂ)‖ = r ^ (n + 1) := by
    intro n
    rw [eta_q_eq_pow, norm_pow, norm_exp_two_pi_i]
  have hFactorNe : ∀ n, (1 - eta_q n (z : ℂ)) ≠ 0 := fun n => one_sub_eta_q_ne_zero n z.2
  have hsum : Summable fun n => ‖eta_q n (z : ℂ)‖ := by
    simpa using summable_eta_q z
  have hLogEstimate9 : Summable fun n => Complex.log (1 - eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hsum.of_norm.neg
  have hbound : ∀ n, ‖Complex.log (1 - eta_q n (z : ℂ))‖ ≤ 3 / 2 * r ^ (n + 1) := by
    intro n
    have hEtaNormLe : ‖-eta_q n (z : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_neg, hnorm]
      exact (pow_le_of_le_one hr0 (by linarith) (by omega)).trans hr
    have h := Complex.norm_log_one_add_half_le_self hEtaNormLe
    rw [norm_neg, hnorm] at h
    simpa [sub_eq_add_neg] using h
  have hGeometricSum : HasSum (fun n : ℕ => 3 / 2 * r ^ (n + 1)) (3 / 2 * r * (1 - r)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (3 / 2 * r)
    convert this using 1
    funext n
    ring
  have hLogSummable : Summable fun n => ‖Complex.log (1 - eta_q n (z : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hGeometricSum.summable
  have hL : ‖∑' n, Complex.log (1 - eta_q n (z : ℂ))‖ ≤ 3 * r := by
    calc ‖∑' n, Complex.log (1 - eta_q n (z : ℂ))‖
        ≤ ∑' n, ‖Complex.log (1 - eta_q n (z : ℂ))‖ := norm_tsum_le_tsum_norm hLogSummable
      _ ≤ ∑' n : ℕ, 3 / 2 * r ^ (n + 1) := hLogSummable.tsum_le_tsum hbound hGeometricSum.summable
      _ = 3 / 2 * r * (1 - r)⁻¹ := hGeometricSum.tsum_eq
      _ ≤ 3 * r := by
        have h1 : 0 < 1 - r := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ h1]
        nlinarith
  rw [← Complex.cexp_tsum_eq_tprod hFactorNe hLogEstimate9, Complex.norm_exp]
  have hReLeNorm := Complex.abs_re_le_norm (∑' n, Complex.log (1 - eta_q n (z : ℂ)))
  constructor
  · exact Real.exp_le_exp.mpr (by rw [abs_le] at hReLeNorm; linarith [hReLeNorm.1])
  · exact Real.exp_le_exp.mpr (by rw [abs_le] at hReLeNorm; linarith [hReLeNorm.2])

private lemma norm_discriminant_eq (z : ℍ) :
    ‖discriminant z‖ = Real.exp (-2 * π * z.im) * ‖∏' n, (1 - eta_q n (z : ℂ))‖ ^ 24 := by
  simp only [discriminant, eta, mul_pow, norm_mul, norm_pow, Function.Periodic.norm_qParam]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [UpperHalfPlane.coe_im]
  push_cast
  ring

private lemma norm_discriminant_bounds (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    Real.exp (-2 * π * z.im) * Real.exp (-36) ≤ ‖discriminant z‖ ∧
      ‖discriminant z‖ ≤ Real.exp (-2 * π * z.im) * Real.exp 36 := by
  obtain ⟨h1, h2⟩ := eta_product_norm_bounds2 z hr
  set r := Real.exp (-2 * π * z.im)
  set P := ‖∏' n, (1 - eta_q n (z : ℂ))‖
  have hr0 : 0 < r := Real.exp_pos _
  rw [norm_discriminant_eq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hr0.le
    calc Real.exp (-36) ≤ Real.exp (-(3 * r)) ^ 24 := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
      _ ≤ P ^ 24 := pow_le_pow_left₀ (Real.exp_pos _).le h1 24
  · apply mul_le_mul_of_nonneg_left _ hr0.le
    calc P ^ 24 ≤ Real.exp (3 * r) ^ 24 := pow_le_pow_left₀ (norm_nonneg _) h2 24
      _ ≤ Real.exp 36 := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith

private lemma im_ge_four_fifths_of_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 4 / 5 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

private lemma exp_neg_le_half_of_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    Real.exp (-2 * π * τ.im) ≤ 1 / 2 := by
  have hy := im_ge_four_fifths_of_fd hτ
  have hπ := Real.pi_gt_three
  have h1 : 1 + 1 ≤ Real.exp (2 * π * τ.im) :=
    (Real.add_one_le_exp _).trans' (by nlinarith)
  rw [show -2 * π * τ.im = -(2 * π * τ.im) by ring, Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) two_le_exp_one n

private lemma discriminant_im_pow_le_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    ‖discriminant τ‖ * τ.im ^ 6 ≤ Real.exp 50 := by
  have hy := im_ge_four_fifths_of_fd hτ
  have hπ := Real.pi_gt_three
  obtain ⟨-, h2⟩ := norm_discriminant_bounds τ (exp_neg_le_half_of_fd hτ)
  have hfac : τ.im ^ 6 / (Nat.factorial 6) ≤ Real.exp τ.im :=
    Real.pow_div_factorial_le_exp τ.im (by linarith) 6
  have hImPowLe : τ.im ^ 6 ≤ 720 * Real.exp (2 * π * τ.im) := by
    have hSixFactorial : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hSixFactorial, div_le_iff₀ (by norm_num)] at hfac
    have : Real.exp τ.im ≤ Real.exp (2 * π * τ.im) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hr : Real.exp (-2 * π * τ.im) * τ.im ^ 6 ≤ 720 := by
    have hinv : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-2 * π * τ.im)]
  have hExpFourteen : (720 : ℝ) ≤ Real.exp 14 := by
    have := two_pow_le_exp 14
    norm_num at this
    linarith
  calc ‖discriminant τ‖ * τ.im ^ 6
      ≤ Real.exp (-2 * π * τ.im) * Real.exp 36 * τ.im ^ 6 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (Real.exp (-2 * π * τ.im) * τ.im ^ 6) * Real.exp 36 := by ring
    _ ≤ Real.exp 14 * Real.exp 36 :=
        mul_le_mul_of_nonneg_right (hr.trans hExpFourteen) (Real.exp_pos _).le
    _ = Real.exp 50 := by rw [← Real.exp_add]; norm_num

private lemma discriminant_im_pow_le (z : ℍ) : ‖discriminant z‖ * z.im ^ 6 ≤ Real.exp 50 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h1 := discriminant_im_pow_le_fd hg
  have : SlashInvariantFormClass (CuspForm 𝒮ℒ 12) (CongruenceSubgroup.Gamma 1) 12 :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  have hΔ : CuspForm.discriminant (g • z) = (denom g z) ^ (12 : ℤ) * CuspForm.discriminant z :=
    SlashInvariantForm.slash_action_eqn_SL'' CuspForm.discriminant
      (CongruenceSubgroup.mem_Gamma_one g) z
  simp only [CuspForm.coe_discriminant] at hΔ
  rw [hΔ, ModularGroup.im_smul_eq_div_normSq] at h1
  have hd : denom g z ≠ 0 := denom_ne_zero g z
  have hn : 0 < ‖denom g z‖ := norm_pos_iff.mpr hd
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_zpow] at h1
  convert h1 using 1
  field_simp

private lemma norm_E4_sub_one_le_half (z : ℍ) (hr : Real.exp (-2 * π * z.im) ≤ 1 / 1000) :
    ‖E₄ z - 1‖ ≤ 1 / 2 := by
  set r := Real.exp (-2 * π * z.im) with hrDef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) z
  simp_rw [zpow_natCast] at hE
  rw [tsum_pnat_eq_tsum_succ (f := fun n ↦
    (ArithmeticFunction.sigma (4 - 1) n : ℂ) * Complex.exp (2 * π * Complex.I * z) ^ n)] at hE
  have hB : (2 * ((4 : ℕ) : ℂ) / ((bernoulli 4 : ℚ) : ℂ)) = -240 := by
    rw [show bernoulli 4 = -1 / 30 by decide +kernel]
    push_cast
    norm_num
  set S := ∑' n : ℕ, (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
    Complex.exp (2 * π * Complex.I * z) ^ (n + 1) with hS
  have hE4Sub : E₄ z - 1 = 240 * S := by
    change ModularForm.E _ z - 1 = _
    rw [hE, hB]
    ring
  have hTermBound : ∀ n : ℕ, ‖(ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * z) ^ (n + 1)‖ ≤ r * (16 * r) ^ n := by
    intro n
    rw [norm_mul, norm_pow, norm_exp_two_pi_i, Complex.norm_natCast]
    have hσ : (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℝ) ≤ 16 ^ n := by
      have h1 := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
      have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h3 : (n + 1) ^ 4 ≤ 16 ^ n := by
        calc (n + 1) ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left h2 4
          _ = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast h1.trans h3
    calc (ArithmeticFunction.sigma (4 - 1) (n + 1) : ℝ) * r ^ (n + 1)
        ≤ 16 ^ n * r ^ (n + 1) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = r * (16 * r) ^ n := by ring
  have hGeometricSum : HasSum (fun n : ℕ => r * (16 * r) ^ n) (r * (1 - 16 * r)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left r
  have hsn : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma (4 - 1) (n + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * z) ^ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hTermBound hGeometricSum.summable
  have hSNorm : ‖S‖ ≤ 2 * r := by
    calc ‖S‖ ≤ _ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, r * (16 * r) ^ n := hsn.tsum_le_tsum hTermBound hGeometricSum.summable
      _ = r * (1 - 16 * r)⁻¹ := hGeometricSum.tsum_eq
      _ ≤ 2 * r := by
        have h1 : 0 < 1 - 16 * r := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ h1]
        nlinarith
  rw [hE4Sub, norm_mul]
  norm_num
  linarith

private lemma half_le_norm_E4 (z : ℍ) (hz : 2 ≤ z.im) : 1 / 2 ≤ ‖E₄ z‖ := by
  have hπ := Real.pi_gt_three
  have hr : Real.exp (-2 * π * z.im) ≤ 1 / 1000 := by
    have h12 : Real.exp (-2 * π * z.im) ≤ Real.exp (-(12 : ℕ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have h := two_pow_le_exp 12
    rw [Real.exp_neg] at h12
    have : (1 : ℝ) / 1000 ≥ (Real.exp (12 : ℕ))⁻¹ := by
      rw [ge_iff_le, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h ⊢
      linarith
    linarith
  have h := norm_E4_sub_one_le_half z hr
  have := norm_sub_norm_le (1 : ℂ) (E₄ z)
  rw [norm_sub_rev] at h
  simp only [norm_one] at this
  linarith

private lemma j_ratio_eq_E4_cube_div {c₄ c₆ μ : ℂ} {τ : ℍ} (h : IsScaledEisensteinPair c₄ c₆ τ μ) :
    1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) = E₄ τ ^ 3 / discriminant τ := by
  obtain ⟨hμ, h4, hSixFactorial⟩ := h
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hDiscNonvanishing := discriminant_ne_zero τ
  have hE : E₄ τ ^ 3 - E₆ τ ^ 2 = 1728 * discriminant τ := by
    rw [hΔ]; ring
  rw [h4, hSixFactorial, show (μ ^ 4 * E₄ τ) ^ 3 - (μ ^ 6 * E₆ τ) ^ 2 = μ ^ 12 * (E₄ τ ^ 3 - E₆ τ ^ 2) by ring,
    hE]
  field_simp

private lemma discriminant_lower_bound_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    Real.exp (-60) ≤ ‖discriminant τ‖ * τ.im ^ 6 * max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := by
  have hy := im_ge_four_fifths_of_fd hτ
  have hy2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hDiscNonvanishing : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr (discriminant_ne_zero τ)
  rcases lt_or_ge τ.im 2 with hlt | hControl4
  · obtain ⟨h1, -⟩ := norm_discriminant_bounds τ (exp_neg_le_half_of_fd hτ)
    have hπ := Real.pi_lt_d2
    have hr : Real.exp (-13) ≤ Real.exp (-2 * π * τ.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hImSixthLower : (1 : ℝ) / 4 ≤ τ.im ^ 6 := by
      have : τ.im ^ 6 = (τ.im ^ 2) ^ 3 := by ring
      rw [this]
      have hImSqGe : (3 : ℝ) / 4 ≤ τ.im ^ 2 := by linarith
      calc (1 : ℝ) / 4 ≤ (3 / 4) ^ 3 := by norm_num
        _ ≤ (τ.im ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hImSqGe 3
    have hExpNegTwo : Real.exp (-2) ≤ 1 / 4 := by
      have h := two_pow_le_exp 2
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h ⊢
      linarith
    have hD : Real.exp (-49) ≤ ‖discriminant τ‖ := by
      calc Real.exp (-49) = Real.exp (-13) * Real.exp (-36) := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (-2 * π * τ.im) * Real.exp (-36) :=
            mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
        _ ≤ _ := h1
    have hm : (1 : ℝ) ≤ max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := le_max_left _ _
    calc Real.exp (-60) ≤ Real.exp (-49) * Real.exp (-2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ ‖discriminant τ‖ * (1 / 4) :=
          mul_le_mul hD hExpNegTwo (Real.exp_pos _).le hDiscNonvanishing.le
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 := mul_le_mul_of_nonneg_left hImSixthLower hDiscNonvanishing.le
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 * max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := by
          exact le_mul_of_one_le_right (by positivity) hm
  · have hE := half_le_norm_E4 τ hControl4
    have hm : ‖E₄ τ ^ 3 / discriminant τ‖ ≤ max 1 ‖E₄ τ ^ 3 / discriminant τ‖ := le_max_right _ _
    have hq : ‖discriminant τ‖ * ‖E₄ τ ^ 3 / discriminant τ‖ = ‖E₄ τ‖ ^ 3 := by
      rw [norm_div, norm_pow]; field_simp
    have hImSixthLower : (64 : ℝ) ≤ τ.im ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ τ.im ^ 6 := pow_le_pow_left₀ (by norm_num) hControl4 6
    have hE4CubeGe : (1 : ℝ) / 8 ≤ ‖E₄ τ‖ ^ 3 := by
      calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
        _ ≤ ‖E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
    have he : Real.exp (-60) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    calc Real.exp (-60) ≤ 64 * (1 / 8) := by linarith
      _ ≤ τ.im ^ 6 * ‖E₄ τ‖ ^ 3 := mul_le_mul hImSixthLower hE4CubeGe (by norm_num) (by positivity)
      _ = τ.im ^ 6 * (‖discriminant τ‖ * ‖E₄ τ ^ 3 / discriminant τ‖) := by rw [hq]
      _ ≤ τ.im ^ 6 * (‖discriminant τ‖ * max 1 ‖E₄ τ ^ 3 / discriminant τ‖) := by gcongr
      _ = _ := by ring

private lemma discriminant_ratio_lower_bound (τ : ℍ) (p : ℝ) (hp : 0 < p) (D : ℂ) (hD0 : D ≠ 0)
    (hD : ‖D‖ * (τ.im / p) ^ 6 ≤ Real.exp 50) :
    ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * p ^ 6) ≤ ‖discriminant τ / D‖ := by
  have hDNormPos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hy := τ.im_pos
  rw [norm_div, div_le_div_iff₀ (by positivity) hDNormPos]
  have hD' : ‖D‖ * τ.im ^ 6 ≤ Real.exp 50 * p ^ 6 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hD
    exact hD
  have hΔ := norm_nonneg (discriminant τ)
  calc ‖discriminant τ‖ * τ.im ^ 6 * ‖D‖ = ‖discriminant τ‖ * (‖D‖ * τ.im ^ 6) := by ring
    _ ≤ ‖discriminant τ‖ * (Real.exp 50 * p ^ 6) := mul_le_mul_of_nonneg_left hD' hΔ

theorem log_norm_lower_bound : DiscriminantRatioLowerBound := by
  intro p _ τ c₄ c₆ μ a hp hτ hCoeffEq _ _
  rw [j_ratio_eq_E4_cube_div hCoeffEq]
  set M := max 1 ‖E₄ τ ^ 3 / discriminant τ‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hTauBound := discriminant_lower_bound_fd hτ
  have hy := τ.im_pos
  have hR : ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * (p : ℝ) ^ 6) ≤ ‖discriminantRatio2 τ a‖ := by
    unfold discriminantRatio2
    split_ifs with ha
    · apply discriminant_ratio_lower_bound τ p hp0
      · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp0.ne')) (discriminant_ne_zero _)
      · have h := discriminant_im_pow_le (positivePrime p • τ)
        have hTransformedIm : (positivePrime p • τ).im = p * τ.im := by rw [UpperHalfPlane.pos_real_im]; rfl
        rw [hTransformedIm] at h
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc (p : ℝ) ^ 12 * ‖discriminant (positivePrime p • τ)‖ * (τ.im / p) ^ 6
            = ‖discriminant (positivePrime p • τ)‖ * (p * τ.im) ^ 6 := by field_simp
          _ ≤ _ := h
    · apply discriminant_ratio_lower_bound τ p hp0 _ (discriminant_ne_zero _)
      have h := discriminant_im_pow_le
        (positivePrimeInv p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))
      have hTransformedIm : (positivePrimeInv p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ)).im = τ.im / p := by
        rw [UpperHalfPlane.pos_real_im, UpperHalfPlane.vadd_im]
        simp only [positivePrimeInv]
        ring
      rwa [hTransformedIm] at h
  have hpos : 0 < Real.exp (-110) / (M * (p : ℝ) ^ 6) := by positivity
  have hB : Real.exp (-110) / (M * (p : ℝ) ^ 6) ≤ ‖discriminantRatio2 τ a‖ := by
    calc Real.exp (-110) / (M * (p : ℝ) ^ 6)
        = Real.exp (-60) / M / (Real.exp 50 * (p : ℝ) ^ 6) := by
          rw [show Real.exp (-110) = Real.exp (-60) / Real.exp 50 by
            rw [← Real.exp_sub]; norm_num]
          field_simp
      _ ≤ ‖discriminant τ‖ * τ.im ^ 6 / (Real.exp 50 * (p : ℝ) ^ 6) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          exact hTauBound
      _ ≤ _ := hR
  have hLogEstimate9 := Real.log_le_log hpos hB
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_exp] at hLogEstimate9
  have hLogNonneg : 0 ≤ Real.log p := Real.log_nonneg hp1
  push_cast at hLogEstimate9
  linarith

end ArithmeticResults
