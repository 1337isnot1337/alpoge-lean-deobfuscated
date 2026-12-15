/- Reading edition
Under the stated condition on u, constructs a local coordinate for j and a determinant-p
Möbius transformation whose derivative raised to the ramification index equals u.
-/

module
public import P.AdditionalResults.S.SinglePublicImportForwarder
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

private lemma hasDerivAt_mobius {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    HasDerivAt (integerMobiusTransform a b c d) ((a * d - b * c) / ((c : ℂ) * τ + d) ^ 2) τ := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ (a : ℂ) * τ + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun τ : ℂ ↦ (c : ℂ) * τ + d) c τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  convert h1.div h2 h using 1
  · funext x
    simp [integerMobiusTransform]
  · ring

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
  have hESixZero2 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply weightTwelveCombination_ne_zero z
  rw [unnormalizedDiscriminant2, hz', hESixZero2, h]
  ring

private lemma exists_equivariant_modular_root {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (hWeightProd : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (hTauImPos2 : 0 < τ₀.im)
    (hR : integerMobiusTransform 0 (-1) 1 d₀ τ₀ = τ₀) (hZero63 : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (integerMobiusTransform 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / unnormalizedDiscriminant2 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    analyticAt_modularForm_ofComplex f hTauImPos2
  have hH := analyticAt_weightTwelveCombination hTauImPos2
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
    rw [this] at hTauImPos2
    simp at hTauImPos2
  have hAnalyticAtTau : AnalyticAt ℂ (integerMobiusTransform 0 (-1) 1 d₀) τ₀ := analyticAt_mobius (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [hZero63], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, hZero63, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have hContAt : ContinuousAt (integerMobiusTransform 0 (-1) 1 d₀) τ₀ := hAnalyticAtTau.continuousAt
    have hEventuallyImPos : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hTauImPos2
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have hNonzero : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (integerMobiusTransform 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq hContAt hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have hEventuallyPow : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [hEventuallyImPos, hNonzero] with τ hτ hDiffAt
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, hWeightProd, weightTwelveCombination_transform (by norm_num) hτ]
      have h1 := weightTwelveCombination_ne_zero τ
      push_cast
      field_simp
    have hqAtTau : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [eventually_eq_of_pow_eq_one hqc he hEventuallyPow, hEventuallyImPos] with τ hq hτ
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

private lemma eventually_mobius_denominator_ne_zero {c d z₀ : ℂ} (h : c * z₀ + d ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, c * z + d ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ c * z + d) z₀).eventually_ne h

theorem exists_prime_det_j_coordinate {p : ℕ} {j₀ : ℤ} {u : ℂ} (hp : p.Prime)
    (hu : isSpecialJPrimeSlope p j₀ u) :
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ integerMobiusTransform a b c d τ₀ = τ₀ ∧
      deriv (integerMobiusTransform a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (integerMobiusTransform a b c d τ) = integerMobiusTransform a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, complexModularJ τ = j₀ + g τ ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hu⟩ | ⟨rfl, hθ, hab, hu⟩⟩ := hu
  · obtain ⟨β, hβ, hBetaSqEq⟩ : ∃ β : ℤ, (β : ℂ) * I = b * θ ∧ β ^ 2 = b ^ 2 := by
      have h : (θ - I) * (θ + I) = 0 := by linear_combination hθ - I_sq
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨b, by rw [sub_eq_zero.mp h], rfl⟩
      · exact ⟨-b, by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring, by ring⟩
    rw [← hβ] at hu
    have hDet40 : a * a - β * (-β) = (p : ℤ) := by linear_combination hab + hBetaSqEq
    set D : ℂ := ((-β : ℤ) : ℂ) * I + (a : ℤ) with hDEq15
    have hpGaussianFactor : (p : ℂ) = (a + β * I) * D := by
      have : ((a * a - β * (-β) : ℤ) : ℂ) = p := by exact_mod_cast hDet40
      push_cast at this
      rw [hDEq15]
      push_cast
      linear_combination -this + (β : ℂ) ^ 2 * I_sq
    have hP : (a : ℂ) + β * I ≠ 0 := fun h ↦ hp0 (by rw [hpGaussianFactor, h, zero_mul])
    have hD : D ≠ 0 := fun h ↦ hp0 (by rw [hpGaussianFactor, h, mul_zero])
    rw [hpGaussianFactor] at hu
    have hUMulDSq : u * D ^ 2 = ((a : ℂ) + β * I) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP) (by linear_combination hu)
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : integerMobiusTransform 0 (-1) 1 0 I = I := by simp [integerMobiusTransform, Complex.div_I]
    have hESixZero2 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modularForm_mobius_transform (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have hIPowSix : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [hIPowSix] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, hgRel, hgOrder⟩ := exists_equivariant_modular_root (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR hESixZero2 (deriv_E6_ne_zero_of_eq_zero hIm hESixZero2)
    have hNegBetaIMulAddNeZero : ((-β : ℤ) : ℂ) * I + (a : ℤ) ≠ 0 := hD
    have hAI : (a : ℂ) * I + β ≠ 0 := by
      rw [show (a : ℂ) * I + β = I * D by rw [hDEq15]; push_cast; linear_combination (β : ℂ) * I_sq]
      exact mul_ne_zero I_ne_zero hD
    refine ⟨g, integerMobiusTransform 0 (-1) 1 0, I, -1, 2, a, β, -β, a, by norm_num,
      IsPrimitiveRoot.neg_one 0 (by norm_num), hIm, hDet40, hg, hg0, hg1,
      analyticAt_mobius (by simp), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integerMobiusTransform, div_eq_iff hNegBetaIMulAddNeZero]
      push_cast
      linear_combination (β : ℂ) * I_sq
    · rw [(hasDerivAt_mobius hNegBetaIMulAddNeZero).deriv]
      have hN : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) - ((β : ℤ) : ℂ) * ((-β : ℤ) : ℂ) = p := by
        exact_mod_cast hDet40
      rw [hN, ← hDEq15, hpGaussianFactor, show (a + β * I) * D / D ^ 2 = (a + β * I) / D by field_simp,
        div_pow, div_eq_iff (pow_ne_zero 2 hD)]
      linear_combination -hUMulDSq
    · filter_upwards [hgRel] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · have h1 : ∀ᶠ τ in 𝓝 I, τ ≠ 0 := continuousAt_id.eventually_ne I_ne_zero
      have h2 : ∀ᶠ τ in 𝓝 I, ((-β : ℤ) : ℂ) * τ + (a : ℤ) ≠ 0 := eventually_mobius_denominator_ne_zero hNegBetaIMulAddNeZero
      have h3 : ∀ᶠ τ in 𝓝 I, (a : ℂ) * τ + β ≠ 0 := eventually_mobius_denominator_ne_zero hAI
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      push_cast at h2 ⊢
      have hBetaAddATauNeZero : (β : ℂ) + a * τ ≠ 0 := by rw [add_comm]; exact h3
      have h2' : (a : ℂ) - τ * β ≠ 0 := fun h ↦ by
        apply h2
        linear_combination h
      have h4 : (a : ℂ) + β * τ⁻¹ ≠ 0 := by
        rw [show (a : ℂ) + β * τ⁻¹ = (a * τ + β) / τ by field_simp]
        exact div_ne_zero h3 h1
      have key : ((0 : ℂ) * ((a * τ + β) / (-β * τ + a)) + -1) /
            (1 * ((a * τ + β) / (-β * τ + a)) + 0) =
          (a * (-1 / τ) + β) / (-β * (-1 / τ) + a) := by
        have hm0 : ((a : ℂ) * τ + β) / (-β * τ + a) ≠ 0 := div_ne_zero h3 h2
        rw [show (a : ℂ) * (-1 / τ) + β = (β * τ - a) / τ by field_simp; ring,
          show -(β : ℂ) * (-1 / τ) + a = (a * τ + β) / τ by field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, add_zero,
          div_eq_div_iff hm0 h3, mul_div_assoc', eq_div_iff h2]
        ring
      simp only [integerMobiusTransform]
      push_cast
      simpa using key
    · filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hIm] with τ hτ
      rw [hgOrder τ, complexModularJ]
      have h0 := weightTwelveCombination_ne_zero τ
      simp only [unnormalizedDiscriminant2] at h0 ⊢
      push_cast
      field_simp
      ring
  · set ρ : ℂ := ellipticCubeRoot with hRhoDef2
    have hρ : ρ ^ 2 + ρ + 1 = 0 := ellipticCubeRoot_quadratic
    have hRhoCube : ρ ^ 3 = 1 := ellipticCubeRoot_isPrimitiveRoot.pow_eq_one
    have hIm : 0 < ρ.im := ellipticCubeRoot_im_pos
    obtain ⟨x, y, hxy, hDet40⟩ : ∃ x y : ℤ, (x : ℂ) - y * ρ = a + b * θ ∧
        x * (x + y) - (-y) * y = (p : ℤ) := by
      have h : (θ - ρ) * (θ + 1 + ρ) = 0 := by linear_combination hθ - hρ
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨a, -b, by rw [sub_eq_zero.mp h]; push_cast; ring, by linear_combination hab⟩
      · exact ⟨a - b, b, by rw [show θ = -1 - ρ by linear_combination h]; push_cast; ring,
          by linear_combination hab⟩
    rw [← hxy] at hu
    set α : ℂ := ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) with hValueEq14
    have hpEisensteinFactor : (p : ℂ) = α * (x - y * ρ) := by
      have : ((x * (x + y) - (-y) * y : ℤ) : ℂ) = p := by exact_mod_cast hDet40
      push_cast at this
      rw [hValueEq14]
      push_cast
      linear_combination -this + (y : ℂ) ^ 2 * hρ
    have hP : (x : ℂ) - y * ρ ≠ 0 := fun h ↦ hp0 (by rw [hpEisensteinFactor, h, mul_zero])
    have hα : α ≠ 0 := fun h ↦ hp0 (by rw [hpEisensteinFactor, h, zero_mul])
    rw [hpEisensteinFactor] at hu
    have hUMulAlphaCube : u * α ^ 3 = ((x : ℂ) - y * ρ) ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 3 hP) (by linear_combination hu)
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
    obtain ⟨g, hg, hg0, hg1, hgRel, hgOrder⟩ := exists_equivariant_modular_root (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (deriv_E4_ne_zero_of_eq_zero hIm h4)
    have hYRhoAddNeZero : ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) ≠ 0 := hα
    have hB : ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) ≠ 0 := by
      rw [show ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) = α * (ρ + 1) by
        rw [hValueEq14]; push_cast; linear_combination (-(y : ℂ)) * hρ]
      exact mul_ne_zero hα hRhoAddNe
    refine ⟨g, integerMobiusTransform 0 (-1) 1 1, ρ, ρ ^ 2, 3, x, -y, y, x + y, by norm_num, hprim, hIm, hDet40,
      hg, hg0, hg1, analyticAt_mobius (by push_cast; simpa using hRhoAddNe), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integerMobiusTransform, div_eq_iff hYRhoAddNeZero]
      push_cast
      linear_combination (-(y : ℂ)) * hρ
    · rw [(hasDerivAt_mobius hYRhoAddNeZero).deriv]
      have hN : ((x : ℤ) : ℂ) * ((x + y : ℤ) : ℂ) - ((-y : ℤ) : ℂ) * ((y : ℤ) : ℂ) = p := by
        exact_mod_cast hDet40
      rw [hN, ← hValueEq14, hpEisensteinFactor,
        show α * ((x : ℂ) - y * ρ) / α ^ 2 = ((x : ℂ) - y * ρ) / α by field_simp, div_pow,
        div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination -hUMulAlphaCube
    · filter_upwards [hgRel] with τ h
      rw [h, hζ]
    · have h1 : ∀ᶠ τ in 𝓝 ρ, (1 : ℂ) * τ + 1 ≠ 0 := eventually_mobius_denominator_ne_zero (by simpa using hRhoAddNe)
      have h2 : ∀ᶠ τ in 𝓝 ρ, ((y : ℤ) : ℂ) * τ + ((x + y : ℤ) : ℂ) ≠ 0 := eventually_mobius_denominator_ne_zero hYRhoAddNeZero
      have h3 : ∀ᶠ τ in 𝓝 ρ, ((x + y : ℤ) : ℂ) * τ + (x : ℤ) ≠ 0 := eventually_mobius_denominator_ne_zero hB
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      rw [one_mul] at h1
      push_cast at h2 h3
      have key : ((0 : ℂ) * ((x * τ + -y) / (y * τ + (x + y))) + -1) /
            (1 * ((x * τ + -y) / (y * τ + (x + y))) + 1) =
          (x * (-1 / (τ + 1)) + -y) / (y * (-1 / (τ + 1)) + (x + y)) := by
        rw [show (x : ℂ) * (-1 / (τ + 1)) + -y = -(y * τ + (x + y)) / (τ + 1) by field_simp; ring,
          show (y : ℂ) * (-1 / (τ + 1)) + (x + y) = ((x + y) * τ + x) / (τ + 1) by
            field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, div_add_one h2,
          show (x : ℂ) * τ + -y + (y * τ + (x + y)) = (x + y) * τ + x by ring,
          div_div_eq_mul_div]
        ring
      simp only [integerMobiusTransform]
      push_cast
      simpa using key
    · filter_upwards with τ
      rw [hgOrder τ, complexModularJ]
      simp only [unnormalizedDiscriminant2]
      push_cast
      ring

end ArithmeticResults
