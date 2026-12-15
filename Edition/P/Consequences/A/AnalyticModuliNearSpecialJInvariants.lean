/- Reading edition
Constructs analytic paths τ(t) and μ(t) near the elliptic points i and ρ that realize the
special curves with j equal to 0 or 1728, using an analytic local inverse of E4 or E6.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.J.JInvariantCuspBehaviour
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def specialJBasePoint (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma analyticAt_modularForm_ofComplex2 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modularForm_transform_ofComplex {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (integerMobiusTransform a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = integerMobiusTransform a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, integerMobiusTransform]
  have h1 : UpperHalfPlane.ofComplex (integerMobiusTransform a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma e4_cube_sub_e6_sq_ne_zero2 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma exists_analytic_nth_root2 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma deriv_E6_ne_zero_of_eq_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply e4_cube_sub_e6_sq_ne_zero2 z
  rw [hz', h4, h]
  ring

private lemma deriv_E4_ne_zero_of_eq_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have hESix2 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply e4_cube_sub_e6_sq_ne_zero2 z
  rw [hz', hESix2, h]
  ring

private lemma exists_analytic_local_inverse2 {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma exists_analytic_normalizing_path {weightF weightG2 : ℕ} (F : ModularForm 𝒮ℒ weightF) (G : ModularForm 𝒮ℒ weightG2)
    (hAlgK : weightF ≠ 0) {τ₀ : ℂ} (hImPos19 : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (hDerivNe24 : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ weightF * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ weightF ∧
      μ t ^ weightG2 * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ weightG2 * t := by
  have hFa := analyticAt_modularForm_ofComplex2 F hImPos19
  have hGroupAux := analyticAt_modularForm_ofComplex2 G hImPos19
  obtain ⟨n, hn, hnk⟩ := exists_analytic_nth_root2 hFa hF hAlgK
  have hNTauNe : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow hAlgK])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ weightG2 with hgDef2
  have hga : AnalyticAt ℂ g τ₀ := hGroupAux.div (hn.pow weightG2) (pow_ne_zero _ hNTauNe)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ weightG2 -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ weightG2) τ₀) / (n τ₀ ^ weightG2) ^ 2) τ₀ :=
      hGroupAux.differentiableAt.hasDerivAt.div (hn.pow weightG2).differentiableAt.hasDerivAt
        (pow_ne_zero _ hNTauNe)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hDerivNe24 (pow_ne_zero _ hNTauNe)) (pow_ne_zero _ (pow_ne_zero _ hNTauNe))
  obtain ⟨τ, hTauAnalytic3, hTauZero6, hTauSpec⟩ := exists_analytic_local_inverse2 hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), hTauAnalytic3,
    analyticAt_const.div (hn.comp_of_eq hTauAnalytic3 hTauZero6) (by simpa [hTauZero6] using hNTauNe), hTauZero6, ?_⟩
  have hTauContinuous : ContinuousAt τ 0 := hTauAnalytic3.continuousAt
  have hImPosEventually : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp hTauContinuous
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [hTauZero6]; exact hImPos19))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq hTauContinuous hTauZero6).eventually_ne (by simpa [hTauZero6] using hNTauNe)
  filter_upwards [hImPosEventually, hnt, hTauSpec] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ weightG2 ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma specialJFamily_c4_c6 (t : ℂ) :
    (specialJFamily 1728 t).c₄ = 1296 ∧ (specialJFamily 1728 t).c₆ = 46656 * t ∧
      (specialJFamily 0 t).c₄ = 1296 * t ∧ (specialJFamily 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [specialJFamily, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem exists_analytic_modulus_near_special_j (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = specialJBasePoint j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ IsScaledEisensteinPair (specialJFamily j₀ t).c₄ (specialJFamily j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with hRhoDef2
    have hRhoPrimitive : IsPrimitiveRoot ρ 3 := by
      simpa [hRhoDef2] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := hRhoPrimitive.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have hRhoCube : ρ ^ 3 = 1 := hRhoPrimitive.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [hRhoDef2, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hRhoAddNe : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : integerMobiusTransform 0 (-1) 1 1 ρ = ρ := by
      rw [integerMobiusTransform, div_eq_iff (by push_cast; simpa using hRhoAddNe)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := hRhoPrimitive.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modularForm_transform_ofComplex (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * hRhoCube
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have hESix2 : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro hESix2
      apply e4_cube_sub_e6_sq_ne_zero2 ρ
      rw [h4, hESix2]
      ring
    obtain ⟨τ, μ, hTauAnalytic3, hMuAnalytic, hTauZero6, hEventually76⟩ := exists_analytic_normalizing_path ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm hESix2 h4 (deriv_E4_ne_zero_of_eq_zero hIm h4)
    refine ⟨τ, μ, hTauAnalytic3, hMuAnalytic, by rw [hTauZero6, specialJBasePoint]; simp [hRhoDef2], ?_⟩
    filter_upwards [hEventually76] with t ⟨ht, hμ, hSecondForm2, hFourT⟩
    obtain ⟨-, -, hC4Eq2, hC6Eq2⟩ := specialJFamily_c4_c6 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hC4Eq2, hFourT]; norm_num
    · rw [hC6Eq2, hSecondForm2]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : integerMobiusTransform 0 (-1) 1 0 I = I := by simp [integerMobiusTransform, Complex.div_I]
    have hESix2 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modularForm_transform_ofComplex (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have hIPowSix : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [hIPowSix] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply e4_cube_sub_e6_sq_ne_zero2 I
      rw [h4, hESix2]
      ring
    obtain ⟨τ, μ, hTauAnalytic3, hMuAnalytic, hTauZero6, hEventually76⟩ := exists_analytic_normalizing_path ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 hESix2 (deriv_E6_ne_zero_of_eq_zero hIm hESix2)
    refine ⟨τ, μ, hTauAnalytic3, hMuAnalytic, by rw [hTauZero6, specialJBasePoint]; simp, ?_⟩
    filter_upwards [hEventually76] with t ⟨ht, hμ, hFourT, hSecondForm2⟩
    obtain ⟨hC4Eq2, hC6Eq2, -, -⟩ := specialJFamily_c4_c6 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hC4Eq2, hFourT]; norm_num
    · rw [hC6Eq2, hSecondForm2]; norm_num

end ArithmeticResults
