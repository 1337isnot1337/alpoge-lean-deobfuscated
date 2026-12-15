/- Reading edition
Constructs local coordinates at the elliptic points i and exp(2πi/3) and uses commuting
Möbius transformations to express the transformed j-invariant locally in terms of j.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.A.AnalyticDescentThroughCyclicQuotient
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace ArithmeticResults

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def unnormalizedDiscriminant2 (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma analyticAt_modularForm_ofComplex {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modularForm_mobius_transform {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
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

private lemma weightTwelveCombination_ne_zero (z : ℂ) : unnormalizedDiscriminant2 z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [unnormalizedDiscriminant2] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma analyticAt_weightTwelveCombination {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ unnormalizedDiscriminant2 z :=
  ((analyticAt_modularForm_ofComplex ModularForm.E₄ hz).pow 3).sub
    ((analyticAt_modularForm_ofComplex ModularForm.E₆ hz).pow 2)

private lemma weightTwelveCombination_transform {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    unnormalizedDiscriminant2 (integerMobiusTransform a b c d z) = (c * z + d) ^ 12 * unnormalizedDiscriminant2 z := by
  simp only [unnormalizedDiscriminant2]
  rw [modularForm_mobius_transform (k := 4) ModularForm.E₄ h hz,
    modularForm_mobius_transform (k := 6) ModularForm.E₆ h hz]
  ring

private lemma exists_analytic_nth_root2 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma eventually_eq_of_pow_eq_one {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz hLt
  by_contra hNonzero
  exact hz ⟨hLt, hNonzero⟩

private lemma analyticAt_mobius {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (integerMobiusTransform a b c d) τ := by
  unfold integerMobiusTransform
  fun_prop (disch := exact h)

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
  apply weightTwelveCombination_ne_zero z
  rw [unnormalizedDiscriminant2, hz', h4, h]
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
  have hESixZero : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply weightTwelveCombination_ne_zero z
  rw [unnormalizedDiscriminant2, hz', hESixZero, h]
  ring

private lemma exists_equivariant_modular_root {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (hWeightProd : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (hImPos18 : 0 < τ₀.im)
    (hR : integerMobiusTransform 0 (-1) 1 d₀ τ₀ = τ₀) (hZero63 : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (integerMobiusTransform 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / unnormalizedDiscriminant2 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    analyticAt_modularForm_ofComplex f hImPos18
  have hH := analyticAt_weightTwelveCombination hImPos18
  obtain ⟨s, hs, hsn⟩ := exists_analytic_nth_root2 (h := fun z ↦ 1728 / unnormalizedDiscriminant2 z)
    (analyticAt_const.div hH (weightTwelveCombination_ne_zero τ₀))
    (div_ne_zero (by norm_num) (weightTwelveCombination_ne_zero τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (weightTwelveCombination_ne_zero z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : integerMobiusTransform 0 (-1) 1 d₀ τ₀ = 0 := by simp [integerMobiusTransform, h0]
    rw [hR] at this
    rw [this] at hImPos18
    simp at hImPos18
  have hAnalytic21 : AnalyticAt ℂ (integerMobiusTransform 0 (-1) 1 d₀) τ₀ := analyticAt_mobius (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [hZero63], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, hZero63, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have hContAt : ContinuousAt (integerMobiusTransform 0 (-1) 1 d₀) τ₀ := hAnalytic21.continuousAt
    have hImCond : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hImPos18
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have hNonzero : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (integerMobiusTransform 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq hContAt hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have hEventuallyPow : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [hImCond, hNonzero] with τ hτ hDiffAt
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, hWeightProd, weightTwelveCombination_transform (by norm_num) hτ]
      have h1 := weightTwelveCombination_ne_zero τ
      push_cast
      field_simp
    have hqAtTau : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [eventually_eq_of_pow_eq_one hqc he hEventuallyPow, hImCond] with τ hq hτ
    rw [hqAtTau] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [modularForm_mobius_transform f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def ellipticCubeRoot : ℂ := cexp (2 * Real.pi * I / 3)

private lemma ellipticCubeRoot_isPrimitiveRoot : IsPrimitiveRoot ellipticCubeRoot 3 := by
  simpa [ellipticCubeRoot] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma ellipticCubeRoot_quadratic : ellipticCubeRoot ^ 2 + ellipticCubeRoot + 1 = 0 := by
  have := ellipticCubeRoot_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma ellipticCubeRoot_im_pos : 0 < ellipticCubeRoot.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [ellipticCubeRoot, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma exists_elliptic_j_coordinate {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ integerMobiusTransform 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (integerMobiusTransform 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, complexModularJ τ = complexModularJ τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : integerMobiusTransform 0 (-1) 1 0 I   = I := by simp [integerMobiusTransform, Complex.div_I]
    have hESixZero : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modularForm_mobius_transform              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have hIPowSix : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [hIPowSix] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, hGEquivariant, hgOrder⟩ := exists_equivariant_modular_root (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR hESixZero (deriv_E6_ne_zero_of_eq_zero hIm hESixZero)
    have hIndexJ : ∀ τ, complexModularJ τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [hgOrder τ, complexModularJ]
      have h0 := weightTwelveCombination_ne_zero τ
      simp only [unnormalizedDiscriminant2] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [hGEquivariant] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [hIndexJ τ, hIndexJ I, hg0]
      ring
  · set ρ : ℂ := ellipticCubeRoot with hRhoDef2
    have hTauRho : τ₀ = ρ := h
    subst hTauRho
    have hρ : ρ ^ 2 + ρ + 1 = 0 := ellipticCubeRoot_quadratic
    have hRhoCube : ρ ^ 3 = 1 := ellipticCubeRoot_isPrimitiveRoot.pow_eq_one
    have hIm : 0 < ρ.im := ellipticCubeRoot_im_pos
    have hRhoAddNe : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : integerMobiusTransform 0 (-1) 1 1 ρ = ρ := by
      rw [integerMobiusTransform, div_eq_iff (by push_cast; simpa using hRhoAddNe)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * hRhoCube
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      ellipticCubeRoot_isPrimitiveRoot.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modularForm_mobius_transform (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, hGEquivariant, hgOrder⟩ := exists_equivariant_modular_root (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (deriv_E4_ne_zero_of_eq_zero hIm h4)
    have hIndexJ : ∀ τ, complexModularJ τ = g τ ^ 3 := by
      intro τ
      rw [hgOrder τ, complexModularJ]
      simp only [unnormalizedDiscriminant2]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [hGEquivariant] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [hIndexJ τ, hIndexJ ρ, hg0]
      ring

private lemma linear_denom_ne_zero {a b c d : ℤ} (hDetPos11 : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have hImCond : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp hImCond).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at hDetPos11

private lemma mobius_comp_apply {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    integerMobiusTransform a b c d (integerMobiusTransform a' b' c' d' τ) =
      integerMobiusTransform (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [integerMobiusTransform]
  push_cast
  have e1 : (a : ℂ) * ((a' * τ + b') / (c' * τ + d')) + b =
      ((a * a' + b * c') * τ + (a * b' + b * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : (c : ℂ) * ((a' * τ + b') / (c' * τ + d')) + d =
      ((c * a' + d * c') * τ + (c * b' + d * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

private lemma quadratic_of_mobius_fixed_point {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : integerMobiusTransform a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [integerMobiusTransform, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma int_relation_zero_of_im_ne_zero {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have hImCond : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp hImCond).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma fixed_point_quadratics_proportional {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := int_relation_zero_of_im_ne_zero (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma eventually_commute_of_common_fix {a b c d d₀ : ℤ} {τ₀ : ℂ} (hImPos18 : 0 < τ₀.im)
    (hDetPos11 : 0 < a * d - b * c) (hfix : integerMobiusTransform a b c d τ₀ = τ₀)
    (hR : integerMobiusTransform 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, integerMobiusTransform 0 (-1) 1 d₀ (integerMobiusTransform a b c d τ) =
      integerMobiusTransform a b c d (integerMobiusTransform 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := quadratic_of_mobius_fixed_point (linear_denom_ne_zero hDetPos11 hImPos18) hfix
  have e2 := quadratic_of_mobius_fixed_point (linear_denom_ne_zero hR1 hImPos18) hR
  obtain ⟨hProportional, hkAddTwo, hRelation⟩ := fixed_point_quadratics_proportional hImPos18.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hImPos18] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [mobius_comp_apply (linear_denom_ne_zero hDetPos11 hτ'), mobius_comp_apply (linear_denom_ne_zero hR1 hτ')]
  congr 1 <;> first | linear_combination hProportional | linear_combination -hProportional | linear_combination hRelation |
    linear_combination -hkAddTwo

theorem elliptic_fixed_point_j_descent : ModularJLocalExpansionAtFixedPoint := by
  intro j₀ τ₀ a b c d _ hImPos18 hEigen hFixAux hDetPos11 hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, hGEquivariant, hgSpec⟩ := exists_elliptic_j_coordinate hEigen
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have hMobAnalytic : AnalyticAt ℂ (integerMobiusTransform a b c d) τ₀ := analyticAt_mobius (linear_denom_ne_zero hDetPos11 hImPos18)
  have hAnalytic21 : AnalyticAt ℂ (integerMobiusTransform 0 (-1) 1 d₀) τ₀ :=
    analyticAt_mobius (linear_denom_ne_zero hR1 hImPos18)
  obtain ⟨ψ, hψ, hPsiNonneg, -, hrel⟩ := analytic_descent_of_commuting_rotation he hζ hg hg0 hg1 hAnalytic21 hR hMobAnalytic hfix
    hGEquivariant (eventually_commute_of_common_fix hImPos18 hDetPos11 hfix hR)
  have hTendsto : Tendsto (integerMobiusTransform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := hMobAnalytic.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, hPsiNonneg, ?_, ?_⟩
  · filter_upwards [hrel, hgSpec, hTendsto.eventually hgSpec] with τ h1 h2 h3
    rw [h3, h2, hFixAux, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds hgSpec] with τ h1 h2
    rw [h2, hFixAux]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end ArithmeticResults
