/- Reading edition
Combines Fourier coefficient estimates, modular inversion and exponential decay to bound
the Mellin transform of a weight two cusp form uniformly on a vertical strip.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
import P.Consequences.P.PolynomialBoundsForSlashCuspDecay
import P.Consequences.R.ReciprocalGammaBoundsNearIntegers
import P.Consequences.F.FourierExpansionStripIntegral
import P.Consequences.W.WeightTwoSlashIntegralChange
import P.Consequences.E.ExponentialErrorAbsorption
import P.Consequences.W.WeightTwoCuspFormMellinContinuation

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup Real MeasureTheory
open scoped MatrixGroups ModularForm

private lemma coe_ofComplex_imaginary {t : ℝ} (ht : 0 < t) :
    ((ofComplex (Complex.I * t) : ℍ) : ℂ) = Complex.I * t := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]

private lemma im_of_complex_I_mul {t : ℝ} (ht : 0 < t) :
    ((ofComplex (Complex.I * t) : ℍ) : ℂ).im = t := by
  rw [coe_ofComplex_imaginary ht]; simp

private lemma abs_coeff_le_sq {a : ℕ → ℤ} (ha : satisfiesDivisorSqrtBound a) (n : ℕ) :
    |(a n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  refine (ha n).trans ?_
  have h1 : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h2 : √(n : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  calc (n.divisors.card : ℝ) * √n ≤ n * n := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = (n : ℝ) ^ 2 := by ring

private lemma cusp_norm_le_exp_series {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a)
    (ha : satisfiesDivisorSqrtBound a) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖f (ofComplex (Complex.I * t))‖ ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma0 M : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hs := ModularForm.hasSum_qExpansion f one_pos hΓ (ofComplex (Complex.I * t))
  have hr : ‖exp (-π)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (by linarith [pi_pos])
  have hg := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).hasSum
  refine hs.norm_le_of_bounded hg fun n => ?_
  rw [hf n, norm_mul, norm_pow, Function.Periodic.norm_qParam, im_of_complex_I_mul (by linarith)]
  have hq : exp (-2 * π * t / 1) ≤ exp (-π) := exp_le_exp.mpr (by nlinarith [pi_pos])
  have ha' : ‖(a n : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
    rw [Complex.norm_intCast]; exact abs_coeff_le_sq ha n
  exact mul_le_mul ha' (pow_le_pow_left₀ (exp_pos _).le hq n) (by positivity) (by positivity)

private lemma slash_S_norm_inv_imaginary (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(F ∣[(2 : ℤ)] ModularGroup.S) (ofComplex (Complex.I * (t⁻¹ : ℝ)))‖ =
      t ^ 2 * ‖F (ofComplex (Complex.I * t))‖ := by
  have hτ := coe_ofComplex_imaginary (inv_pos.mpr ht)
  have hS : ModularGroup.S • ofComplex (Complex.I * (t⁻¹ : ℝ)) = ofComplex (Complex.I * t) := by
    ext1
    rw [modular_S_smul, UpperHalfPlane.coe_mk, hτ, coe_ofComplex_imaginary ht]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [ModularForm.SL_slash_apply, hS, norm_mul, norm_zpow]
  have hd : ‖denom ModularGroup.S (ofComplex (Complex.I * (t⁻¹ : ℝ)))‖ = t⁻¹ := by
    rw [ModularGroup.denom_S, hτ, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), one_mul]
  rw [hd]
  have : t⁻¹ ^ (-(2 : ℤ)) = t ^ 2 := by
    rw [zpow_neg, inv_zpow', zpow_neg, inv_inv]; norm_cast
  rw [this, mul_comm]

private lemma pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * exp (-x) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp x hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h
  calc x ^ n * exp (-x) ≤ exp x * n.factorial * exp (-x) := by gcongr
    _ = n.factorial := by rw [mul_comm (exp x), mul_assoc, ← Real.exp_add]; simp

private lemma rpow_sub_one_le_pow_eleven {σ t : ℝ} (h12 : σ ≤ 12) (ht : 1 ≤ t) :
    t ^ (σ - 1) ≤ t ^ 11 := by
  calc t ^ (σ - 1) ≤ t ^ ((11 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
    _ = t ^ 11 := Real.rpow_natCast t 11

private lemma rpow_sub_one_le_inv {σ t : ℝ} (h0 : 0 ≤ σ) (hPos12 : 0 < t) (ht : t ≤ 1) :
    t ^ (σ - 1) ≤ t⁻¹ := by
  calc t ^ (σ - 1) ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hPos12 ht (by linarith)
    _ = t⁻¹ := Real.rpow_neg_one t

private noncomputable def mellinMajorantConstant (C B : ℝ) : ℝ :=
  2 * (Nat.factorial 13 : ℝ) * |C| + 10240 * |B| + 12 * |C|

private lemma weighted_cusp_norm_le_level_pow {C B : ℝ} {M : ℕ} (hM : 1 ≤ M) (F : ℍ → ℂ)
    (hax : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖(F ∣[(2 : ℤ)] γ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M))
    (hSelection : ∀ t : ℝ, 1 / 2 ≤ t → ‖F (ofComplex (Complex.I * t))‖ ≤ B)
    {σ t : ℝ} (h0 : 0 ≤ σ) (h12 : σ ≤ 12) (ht : 0 < t) :
    t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2) ≤
      mellinMajorantConstant C B * (M : ℝ) ^ 16 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hg0 : 0 ≤ ‖F (ofComplex (Complex.I * t))‖ := norm_nonneg _
  have hrp : 0 ≤ t ^ (σ - 1) := Real.rpow_nonneg ht.le _
  have hC := abs_nonneg C
  have hB := abs_nonneg B
  unfold mellinMajorantConstant
  rcases le_or_gt 2 t with h2 | h2
  · have hMapAux4 : (ofComplex (Complex.I * t)).im = t := im_of_complex_I_mul ht
    have hb := hax 1 _ (hMapAux4 ▸ h2)
    rw [SlashAction.slash_one, hMapAux4] at hb
    have hb' : ‖F (ofComplex (Complex.I * t))‖ ≤ |C| * (M : ℝ) ^ 3 * exp (-t / M) :=
      hb.trans (by gcongr; exact le_abs_self C)
    have hr := rpow_sub_one_le_pow_eleven h12 (by linarith : (1 : ℝ) ≤ t)
    have hx := pow_mul_exp_neg_le_factorial (div_nonneg ht.le hMp.le : 0 ≤ t / M) 13
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ t ^ 11 * (|C| * (M : ℝ) ^ 3 * exp (-t / M)) * (2 * t ^ 2) := by
          gcongr; nlinarith
      _ = 2 * |C| * (M : ℝ) ^ 16 * ((t / M) ^ 13 * exp (-(t / M))) := by
          rw [neg_div]; field_simp
      _ ≤ 2 * |C| * (M : ℝ) ^ 16 * (Nat.factorial 13 : ℝ) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (10240 * |B| + 12 * |C|) * (M : ℝ) ^ 16 := by positivity
          nlinarith
  rcases le_or_gt t (1 / 2) with h3 | h3
  · have hti : 0 < t⁻¹ := inv_pos.mpr ht
    have hMapAux4 : (ofComplex (Complex.I * (t⁻¹ : ℝ))).im = t⁻¹ := im_of_complex_I_mul hti
    have h2' : 2 ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ht]; linarith
    have hb := hax ModularGroup.S _ (hMapAux4 ▸ h2')
    rw [slash_S_norm_inv_imaginary F ht, hMapAux4] at hb
    have hr := rpow_sub_one_le_inv h0 ht (by linarith)
    have hx := pow_mul_exp_neg_le_factorial (div_nonneg hti.le hMp.le : 0 ≤ t⁻¹ / M) 3
    have h6 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 16 := pow_le_pow_right₀ hM1 (by norm_num)
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ t⁻¹ * ‖F (ofComplex (Complex.I * t))‖ * 2 := by gcongr; nlinarith
      _ = 2 * t⁻¹ ^ 3 * (t ^ 2 * ‖F (ofComplex (Complex.I * t))‖) := by
          field_simp
      _ ≤ 2 * t⁻¹ ^ 3 * (|C| * (M : ℝ) ^ 3 * exp (-t⁻¹ / M)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          gcongr; exact le_abs_self C
      _ = 2 * |C| * (M : ℝ) ^ 6 * ((t⁻¹ / M) ^ 3 * exp (-(t⁻¹ / M))) := by
          rw [neg_div]; field_simp
      _ ≤ 2 * |C| * (M : ℝ) ^ 6 * (Nat.factorial 3 : ℝ) := by gcongr
      _ ≤ _ := by
          have e : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          have : 0 ≤ (2 * (Nat.factorial 13 : ℝ) * |C| + 10240 * |B|) * (M : ℝ) ^ 16 := by
            positivity
          rw [e]; nlinarith
  · have hb := hSelection t h3.le
    have hr : t ^ (σ - 1) ≤ 2 ^ 11 := by
      rcases le_or_gt 1 t with h1 | h1
      · exact (rpow_sub_one_le_pow_eleven h12 h1).trans (by gcongr)
      · refine (rpow_sub_one_le_inv h0 ht h1.le).trans ?_
        rw [inv_le_comm₀ ht (by norm_num)]; linarith
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ 2 ^ 11 * |B| * 5 := by
          gcongr
          · exact hb.trans (le_abs_self B)
          · nlinarith
      _ ≤ _ := by
          have : 0 ≤ (2 * (Nat.factorial 13 : ℝ) * |C| + 12 * |C|) * (M : ℝ) ^ 16 := by
            positivity
          have : |B| ≤ |B| * (M : ℝ) ^ 16 := le_mul_of_one_le_right hB (one_le_pow₀ hM1)
          nlinarith

private lemma norm_mellin_le_mul_pi {K : ℝ} (hK0 : 0 ≤ K) (g : ℝ → ℂ) (s : ℂ)
    (hK : ∀ t : ℝ, 0 < t → t ^ (s.re - 1) * ‖g t‖ * (1 + t ^ 2) ≤ K) :
    ‖mellin g s‖ ≤ K * π := by
  unfold mellin
  have hint : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul K
  calc ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • g t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), K * (1 + t ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le hint.integrableOn ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
          le_mul_inv_iff₀ (by positivity)]
        exact hK t ht
    _ ≤ ∫ t, K * (1 + t ^ 2)⁻¹ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => by positivity)
    _ = K * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

private lemma sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : k < 3 ^ k := Nat.lt_pow_self (by norm_num : 1 < 3)
    have e : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [e, pow_succ 3 k]
    linarith

private lemma sq_exp_series_le_two : ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n ≤ 2 := by
  have hr0 : 0 ≤ exp (-π) := (exp_pos _).le
  have hExpPiLower : 6 ≤ exp π := by
    have h1 := Real.add_one_le_exp (π / 2)
    have h2 : exp π = exp (π / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h2]
    nlinarith [pi_gt_three]
  have hr : exp (-π) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num; exact hExpPiLower
  have hRatioNonneg12 : 0 ≤ 3 * exp (-π) := by positivity
  have hRatioLtOne : 3 * exp (-π) < 1 := by linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ 2 * exp (-π) ^ n) := by
    have hn : ‖exp (-π)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
    exact summable_pow_mul_geometric_of_norm_lt_one 2 hn
  calc ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n ≤ ∑' n : ℕ, (3 * exp (-π)) ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum (summable_geometric_of_lt_one hRatioNonneg12 hRatioLtOne)
        rw [mul_pow]
        have : ((n : ℝ)) ^ 2 ≤ 3 ^ n := by exact_mod_cast sq_le_three_pow n
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 n)
    _ = (1 - 3 * exp (-π))⁻¹ := tsum_geometric_of_lt_one hRatioNonneg12 hRatioLtOne
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

private def levelGrowthConstant (n : ℕ) : ℕ := 10 * (4 * (n + 1)) ^ 4

private lemma log_fourth_le_rpow {M k : ℝ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    (1 + log M) ^ 4 ≤ (4 * k) ^ 4 * M ^ (1 / k) := by
  have hl : 0 ≤ log M := Real.log_nonneg hM
  have hkReal : 0 < k := by linarith
  set y := log M / (4 * k) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : 1 + log M ≤ 4 * k * exp y := by
    have he := Real.add_one_le_exp y
    have hlBound3 : log M = 4 * k * y := by rw [hy]; field_simp
    rw [hlBound3]
    nlinarith
  have h2 : (1 + log M) ^ 4 ≤ (4 * k * exp y) ^ 4 :=
    pow_le_pow_left₀ (by linarith) h1 4
  have h3 : (4 * k * exp y) ^ 4 = (4 * k) ^ 4 * M ^ (1 / k) := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith)]
    congr 2
    rw [hy]
    push_cast
    field_simp
  linarith

private lemma level_growth_of_log_bound (h : CuspFormSizeBound) :
    PeterssonBoundWithConstant levelGrowthConstant := by
  intro n M f a hM hf ha
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have hb := h M f a hM hf ha
  have hp := log_fourth_le_rpow hM1 hk
  have e : (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) = M * M ^ (1 / ((n : ℝ) + 1)) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [e]
  unfold levelGrowthConstant
  push_cast
  calc peterssonNormSquared f ≤ 10 * M * (1 + log M) ^ 4 := hb
    _ ≤ 10 * M * ((4 * ((n : ℝ) + 1)) ^ 4 * M ^ (1 / ((n : ℝ) + 1))) := by gcongr
    _ = 10 * (4 * ((n : ℝ) + 1)) ^ 4 * (M * M ^ (1 / ((n : ℝ) + 1))) := by ring

private lemma level_growth_constant_eval : cuspDecayConst levelGrowthConstant = 266244 := by
  decide

private lemma mellin_constant_le_exp_sixty_five :
    (2 * π) ^ (12 : ℝ) *
        mellinMajorantConstant (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) * π ≤ exp 65 := by
  have hB0 : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n := tsum_nonneg fun n => by positivity
  have hTwoLe := sq_exp_series_le_two
  have hK0 : 0 ≤ mellinMajorantConstant (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) := by
    unfold mellinMajorantConstant; positivity
  have hK : mellinMajorantConstant (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) ≤
      3400000000000000 := by
    unfold mellinMajorantConstant
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((266244 : ℕ) : ℝ)), abs_of_nonneg hB0]
    have e : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [e]
    push_cast
    linarith
  have h2π : (2 * π) ^ (12 : ℝ) ≤ 4000000000 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (2 * π) ^ 12 ≤ (6.3 : ℝ) ^ 12 :=
          pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 12
      _ ≤ 4000000000 := by norm_num
  have hPowLower2 : (10 : ℝ) ^ 27 ≤ exp 65 := by
    have he := Real.exp_one_gt_d9
    have hPowBound8 : exp 65 = exp 1 ^ 65 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hPowBound8]
    calc (10 : ℝ) ^ 27 ≤ 2.7 ^ 65 := by norm_num
      _ ≤ exp 1 ^ 65 := pow_le_pow_left₀ (by norm_num) (by linarith) 65
  have h1 := mul_le_mul h2π hK hK0 (by norm_num)
  have h2 := mul_le_mul h1 pi_lt_d2.le pi_pos.le (by positivity)
  refine h2.trans ?_
  norm_num at hPowLower2 ⊢
  linarith

theorem mellin_strip_bound_of_level_estimate (hP : CuspFormSizeBound) : LFunctionStripGrowthBound := by
  intro M f a G hM hf ha hG s hs0 hSumAux11
  have hax : CuspFormDecay 266244 := by
    have h := slash_cusp_decay_of_polynomial_bound levelGrowthConstant qexp_strip_integral_eq_tsum
      (integral_bound_of_error_absorption qexp_strip_integral_eq_tsum weight_two_slash_integral_image) weight_two_slash_integral_image
      (level_growth_of_log_bound hP)
    rwa [level_growth_constant_eval] at h
  set B := ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n with hB
  have hK : 0 ≤ mellinMajorantConstant (266244 : ℕ) B := by unfold mellinMajorantConstant; positivity
  set K := mellinMajorantConstant (266244 : ℕ) B with hKDef
  set A := (2 * π) ^ (12 : ℝ) * K * π with hA
  have hUpper3 : A ≤ exp 65 := mellin_constant_le_exp_sixty_five
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hlog : 0 ≤ log M := Real.log_nonneg hM1
  obtain ⟨-, hGProperty⟩ := (cusp_form_mellin_continuation M f a hM hf).2 G hG s
  rw [hGProperty, div_eq_mul_inv, norm_mul, norm_mul]
  have hm : ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖ ≤ K * (M : ℝ) ^ 16 * π :=
    norm_mellin_le_mul_pi (by positivity) _ s fun t ht =>
      weighted_cusp_norm_le_level_pow hM f (hax M f a hM hf ha) (fun t ht => cusp_norm_le_exp_series f a hf ha ht)
        hs0 hSumAux11 ht
  have h2π : ‖(2 * π : ℂ) ^ s‖ ≤ (2 * π) ^ (12 : ℝ) := by
    have e : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) hSumAux11
  have hΓ : ‖(Complex.Gamma s)⁻¹‖ ≤ exp (35 * (1 + |s.im|)) := by
    have h := explicit_inv_gamma_bound_by_shifts s hs0 hSumAux11
    unfold gammaInvConst at h
    simpa using h
  have hMAux2 : (M : ℝ) ^ 16 = exp (16 * log M) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hMp]
  calc ‖(2 * π : ℂ) ^ s‖ * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ (2 * π) ^ (12 : ℝ) * exp (35 * (1 + |s.im|)) * (K * (M : ℝ) ^ 16 * π) := by
        gcongr
    _ = A * exp (35 * (1 + |s.im|)) * exp (16 * log M) := by rw [hA, ← hMAux2]; ring
    _ ≤ exp 65 * exp (35 * (1 + |s.im|)) * exp (16 * log M) := by gcongr
    _ = exp (65 + 35 * (1 + |s.im|) + 16 * log M) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ exp (100 * (1 + |s.im| + log M)) := by
        apply exp_le_exp.mpr
        have hMapAux4 := abs_nonneg s.im
        nlinarith

end ArithmeticResults
