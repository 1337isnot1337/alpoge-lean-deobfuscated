/- Reading edition
Builds the term-wise integrated q-series of a weight-2 cusp form on Γ0(M), proves
analyticity and derivative formulas, and shows its period differences under Γ0(M) are
independent of the point.
-/

module
public import P.Consequences.E.EichlerPeriodsAndModularDegreeBounds

@[expose] public section

namespace ArithmeticResults.EichlerPeriodStatement

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open Function (Periodic)
open scoped Pointwise
open scoped MatrixGroups ModularForm

lemma norm_div_nat_le (x : ℂ) (n : ℕ) : ‖x / n‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast hn)

theorem summable_norm_mul_pow_of_qseries {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hc : ∀ τ : ℍ, Summable fun n ↦ c n * Periodic.qParam h τ ^ n) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n := by
  intro r hr0 hr1
  set r₀ : ℝ := (1 + r) / 2 with hr0Def
  have hr₀ : 0 < r₀ := by positivity
  have hr0Lt : r₀ < 1 := by linarith
  have hrLe4 : r ≤ r₀ := by linarith
  set t : ℝ := -(h / (2 * π)) * Real.log r₀ with htDef
  have hlog : Real.log r₀ < 0 := Real.log_neg hr₀ hr0Lt
  have ht : 0 < t := by
    have : 0 < h / (2 * π) := by positivity
    rw [htDef]
    nlinarith
  let τ : ℍ := ⟨t * Complex.I, by simpa using ht⟩
  have hq : ‖Periodic.qParam h (τ : ℂ)‖ = r₀ := by
    rw [Periodic.norm_qParam]
    have hMapAux4 : (τ : ℂ).im = t := by simp [τ]
    rw [hMapAux4, show -2 * π * t / h = Real.log r₀ by rw [htDef]; field_simp]
    exact Real.exp_log hr₀
  have hs := summable_norm_iff.mpr (hc τ)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  rw [norm_mul, norm_pow, hq]
  gcongr

theorem analytic_on_integrated_series {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n) :
    AnalyticOnNhd ℂ (fun q : ℂ ↦ ∑' n : ℕ, c n / n * q ^ n) (Metric.ball 0 1) := by
  intro q hq
  rw [mem_ball_zero_iff] at hq
  set r : ℝ := (1 + ‖q‖) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hqr : ‖q‖ < r := by linarith
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 r) ?_
    (Metric.isOpen_ball.mem_nhds (by simpa using hqr))
  refine Complex.differentiableOn_tsum_of_summable_norm (hc r hr0 hr1) (fun n ↦ ?_)
    Metric.isOpen_ball (fun n w hw ↦ ?_)
  · fun_prop
  · rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    gcongr
    exact norm_div_nat_le _ _

lemma has_deriv_integrated_term {h : ℝ} {c : ℕ → ℂ} (hc0 : c 0 = 0) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun z ↦ c n / n * Periodic.qParam h z ^ n)
      (2 * π * Complex.I / h * (c n * Periodic.qParam h w ^ n)) w := by
  have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h w * (2 * π * Complex.I * 1 / h)) w :=
    (((hasDerivAt_id w).const_mul (2 * π * Complex.I)).div_const (h : ℂ)).cexp
  refine ((hq.pow n).const_mul (c n / n)).congr_deriv ?_
  rcases n with _ | m
  · simp [hc0]
  · have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
    push_cast
    ring

theorem has_deriv_integrated_series {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w ↦ ∑' n : ℕ, c n / n * Periodic.qParam h w ^ n)
      (2 * π * Complex.I / h * ∑' n : ℕ, c n * Periodic.qParam h z ^ n) z := by
  set s : ℝ := z.im / 2 with hsDef2
  have hs : 0 < s := by positivity
  have hAtomCount2 : s < z.im := by linarith
  set r : ℝ := Real.exp (-2 * π * s / h) with hrDef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h1 : -2 * π * s / h < 0 := div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hh
    rw [hrDef]
    exact (Real.exp_lt_exp.mpr h1).trans_eq Real.exp_zero
  have hbound : ∀ w : ℂ, s < w.im → ‖Periodic.qParam h w‖ ≤ r := by
    intro w hw
    rw [Periodic.norm_qParam, hrDef]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hh.le)
  have hopen : IsOpen {w : ℂ | s < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have key := hasDerivAt_tsum_of_isPreconnected (u := fun n ↦ 2 * π / h * (‖c n‖ * r ^ n))
    ((hc r hr0 hr1).mul_left _) hopen (convex_halfSpace_im_gt s).isPreconnected
    (fun n w _ ↦ has_deriv_integrated_term (h := h) hc0 n w) (fun n w hw ↦ ?_) hAtomCount2 ?_ hAtomCount2
  · rwa [tsum_mul_left] at key
  · have hw' := hbound w hw
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖(2 * π * Complex.I / h : ℂ)‖ = 2 * π / h := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
        Real.norm_of_nonneg hh.le]
    rw [h2]
    gcongr
  · refine Summable.of_norm_bounded (hc r hr0 hr1) (fun n ↦ ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact norm_div_nat_le _ _
    · exact hbound z hAtomCount2

theorem eq_of_deriv_zero_upper_half {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F 0 z)
    (τ τ' : ℍ) : F τ = F τ' :=
  isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hF z hz).deriv)
    τ.im_pos τ'.im_pos

variable {M : ℕ}

lemma mapGL_T_pow (n : ℤ) :
    Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ n) =
      Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) := by
  rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma one_mem_strict_periods :
    (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  simpa using mapGL_T_pow 1

lemma level_mem_conj_strict_periods (σ : SL(2, ℤ)) :
    (M : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ •
      (Gamma0 M : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, map_inv, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul]
  have hT : ModularGroup.T ^ (M : ℤ) ∈ CongruenceSubgroup.Gamma M := by
    simpa using ModularGroup_T_pow_mem_Gamma (M : ℤ) M dvd_rfl
  have hc := (Gamma_normal M).conj_mem _ hT σ
  refine ⟨σ * ModularGroup.T ^ (M : ℤ) * σ⁻¹, Gamma0_mem.mpr (Gamma_mem.mp hc).2.2.1, ?_⟩
  rw [map_mul, map_mul, map_inv, mapGL_T_pow]
  push_cast
  rfl

lemma cusp_form_constant_coeff_eq_zero (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : hasIntegralQCoefficients f a) : (a 0 : ℂ) = 0 := by
  rw [← ha 0]
  exact CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strict_periods

variable [NeZero M]

lemma has_sum_qexpansion (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : hasIntegralQCoefficients f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Periodic.qParam 1 τ ^ n) (f τ) := by
  have := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strict_periods τ
  have e : (fun n ↦ (a n : ℂ) * Periodic.qParam 1 τ ^ n) =
      fun n ↦ (qExpansion 1 f).coeff n * Periodic.qParam 1 τ ^ n := by
    funext n
    rw [ha n]
  rw [e]
  exact this

theorem has_deriv_eichler_slash (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : hasIntegralQCoefficients f a)
    (σ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ eichlerIntegral a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ := by
  have hc := summable_norm_mul_pow_of_qseries one_pos (fun τ ↦ (has_sum_qexpansion f ha τ).summable)
  have hD := has_deriv_integrated_series one_pos (cusp_form_constant_coeff_eq_zero f ha) hc
    (z := ((σ • τ : ℍ) : ℂ)) (σ • τ).im_pos
  have hDetOne6 : (Matrix.SpecialLinearGroup.mapGL ℝ σ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hDeriv15 := (hasStrictDerivAt_smul (hDetOne6 ▸ one_pos) τ).hasDerivAt
  have key := HasDerivAt.comp_of_eq (hh₂ := hD) (hh := hDeriv15) (hy := by rw [ofComplex_apply]; rfl)
  rw [(has_sum_qexpansion f ha _).tsum_eq] at key
  refine key.congr_deriv ?_
  rw [ModularForm.SL_slash_apply]
  have hden : denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) τ ≠ 0 := denom_ne_zero _ τ
  rw [hDetOne6, Complex.ofReal_one, zpow_neg, zpow_ofNat]
  field_simp
  rfl

theorem period_independent_of_point (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : hasIntegralQCoefficients f a) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 M) (τ τ' : ℍ) :
    eichlerIntegral a (γ • τ) - eichlerIntegral a τ = eichlerIntegral a (γ • τ') - eichlerIntegral a τ' := by
  have hinv : ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) = f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  have hBase4 : ((f : ℍ → ℂ) ∣[(2 : ℤ)] (1 : SL(2, ℤ))) = f := SlashAction.slash_one _ _
  have key := eq_of_deriv_zero_upper_half
    (F := fun z ↦ eichlerIntegral a (γ • ofComplex z) - eichlerIntegral a ((1 : SL(2, ℤ)) • ofComplex z))
    (fun z hz ↦ ?_) τ τ'
  · simpa only [ofComplex_apply, one_smul] using key
  · have h := (has_deriv_eichler_slash f ha γ ⟨z, hz⟩).sub
      (has_deriv_eichler_slash f ha 1 ⟨z, hz⟩)
    rw [hinv, hBase4, sub_self] at h
    exact h

theorem eichler_tendsto_at_cusp (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : hasIntegralQCoefficients f a)
    (σ : SL(2, ℤ)) : ∃ l : ℂ, Tendsto (fun τ : ℍ ↦ eichlerIntegral a (σ • τ)) atImInfty (𝓝 l) := by
  have hh : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hmem := level_mem_conj_strict_periods (M := M) σ
  let F := CuspForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ σ)
  have : Fact (IsCusp OnePoint.infty (ConjAct.toConjAct
      (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ • (Gamma0 M : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hh hmem⟩
  set b : ℕ → ℂ := fun n ↦ (qExpansion (M : ℝ) F).coeff n with hbDef2
  have hNonneg6 : b 0 = 0 := CuspFormClass.qExpansion_coeff_zero F hh hmem
  have hsum : ∀ τ : ℍ,
      HasSum (fun n ↦ b n * Periodic.qParam M τ ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) :=
    fun τ ↦ ModularForm.hasSum_qExpansion (f := F) hh hmem τ
  have hb := summable_norm_mul_pow_of_qseries hh (fun τ ↦ (hsum τ).summable)
  set K : ℂ → ℂ := fun z ↦
    eichlerIntegral a (σ • ofComplex z) - M * ∑' n : ℕ, b n / n * Periodic.qParam M z ^ n with hKDef7
  have hK : ∀ z : ℂ, 0 < z.im → HasDerivAt K 0 z := by
    intro z hz
    have h1 := has_deriv_eichler_slash f ha σ ⟨z, hz⟩
    have h2 := (has_deriv_integrated_series hh hNonneg6 hb hz).const_mul (M : ℂ)
    rw [(hsum ⟨z, hz⟩).tsum_eq] at h2
    convert h1.sub h2 using 1
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [Complex.ofReal_natCast]
    field_simp
    ring
  have hQ := (analytic_on_integrated_series hb 0
    (Metric.mem_ball_self one_pos)).continuousAt
  have hQNonneg : (∑' n : ℕ, b n / n * (0 : ℂ) ^ n) = 0 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  refine ⟨K (I : ℍ), ?_⟩
  have hlim := ((hQ.tendsto.comp (qParam_tendsto_atImInfty hh)).const_mul (M : ℂ)).const_add
    (K (I : ℍ))
  rw [hQNonneg, mul_zero, add_zero] at hlim
  refine hlim.congr (fun τ ↦ ?_)
  have := eq_of_deriv_zero_upper_half hK τ I
  simp only [hKDef7, ofComplex_apply] at this
  simp only [Function.comp_apply, hKDef7, ofComplex_apply]
  rw [← this]
  ring

end ArithmeticResults.EichlerPeriodStatement

namespace ArithmeticResults

open EichlerPeriodStatement

theorem eichler_integral_period_spec : EichlerPeriodStatement := by
  intro M f a hM ha
  have : NeZero M := ⟨by omega⟩
  have hc := summable_norm_mul_pow_of_qseries one_pos (fun τ ↦ (has_sum_qexpansion f ha τ).summable)
  exact ⟨analytic_on_integrated_series (c := fun n ↦ (a n : ℂ)) hc,
    fun σ τ ↦ has_deriv_eichler_slash f ha σ τ, fun γ hγ τ τ' ↦ period_independent_of_point f ha hγ τ τ',
    fun σ ↦ eichler_tendsto_at_cusp f ha σ⟩

end ArithmeticResults
