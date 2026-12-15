/- Reading edition
Combines nonvanishing estimates and analytic continuation to establish first cusp order
invariance and modular transformation laws when either argument has sufficiently large
imaginary part.
-/

module

public import P.AdditionalResults.M.ModularRatioTransformationLaws
public import P.AdditionalResults.M.ModularRatioAdjugateSymmetry
public import P.AdditionalResults.L.LogarithmicSeriesConvergenceNearCusp
public import P.AdditionalResults.M.ModularRatioFourierDecomposition
import P.Consequences.E.EqualModularJValuesDetermineOrbitsPart2

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

private lemma det_map_SL2Z_eq_one2 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma isAdmissible_SL2Z_mul (g : SL(2, ℤ)) (hψ : ψ.IsAdmissible13 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).IsAdmissible13 t := by
  exact hψ.map_SL2Z_mul g

private lemma isAdmissible_adjugate (hψ : ψ.IsAdmissible13 t) : ψ.adjugateMap.IsAdmissible13 t := by
  exact hψ.adjugate_map

omit [Fact p.Prime] in
private lemma norm_qParam_eq2 (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma finiteProduct_ne_zero (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    finiteProduct c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold finiteProduct
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    norm_qParam_eq2, norm_qParam_eq2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma modularRatio_ne_zero (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : modularJ τ₁ ≠ modularJ τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    modularRatio c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : normalizedProduct c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold normalizedProduct
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (finiteProduct_ne_zero c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold modularRatio
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (chartProduct_ne_zero _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (chartProduct_ne_zero _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma mem_fdo_of_bounds {τ : ℍ} (hRe5 : |τ.re| < 1 / 2) (hImPos11 : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, hRe5⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma modularJ_ne {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (hImPos11 : w.im < τ.im) :
    modularJ w ≠ modularJ τ := by
  intro h
  obtain ⟨g, hg⟩ := exists_sl2_smul_of_modular_j_eq h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at hImPos11
    exact lt_irrefl _ hImPos11
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at hImPos11
    exact lt_irrefl _ hImPos11

private lemma re_im_of_dist {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma eq_of_eq_near_cusp {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have hEventuallyEq : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hRe5, hImPos11⟩ := re_im_of_dist hz
    have hImPos : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos hImPos]
    exact h _ hRe5 hImPos11
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hEventuallyEq
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def lowerUnipotent2 (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma lowerUnipotent_map : (lowerUnipotent2 p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent2]

private lemma im_lowerUnipotent_lt (τ : ℍ) (h : 1 < τ.im) :
    (lowerUnipotent2 p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [lowerUnipotent2, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma firstCuspOrder_invariant (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p}
    {R : LevelSubspace p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, HasShiftedQExpansion p A (b i) fun k => β i k)
    (hR : ∀ (ψ : LevelSubspace p) τ₁ τ₂, ψ.IsAdmissible13 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (hDecay7 : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      modularJ τ₁ ≠ modularJ τ₂ → R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂) :
    firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = firstCuspOrder c ψ m₀ N₀ := by
  have hnNeZero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hSupportedInv : ∀ (φ : LevelSubspace p) τ₁ τ₂, φ.IsAdmissible13 t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ hnNeZero]
  have hBDifferentiableOn : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : LevelSubspace p, φ.IsAdmissible13 t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [hSupportedInv _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((hBDifferentiableOn i).const_mul _).mul_const _) _
  have hSupportedTau : ∀ φ : LevelSubspace p, φ.IsAdmissible13 t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [hSupportedInv _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (hBDifferentiableOn i').const_mul _) _
  have hinv : ∀ φ : LevelSubspace p, φ.IsAdmissible13 t → ∀ τ₁ τ₂, R φ (lowerUnipotent2 p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := hDecay7 φ hφ
    obtain ⟨Y, hY⟩ := H.exists_modularRatio_transform ht (isAdmissible_adjugate hφ) (lowerUnipotent2 p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine eq_of_eq_near_cusp (hSupportedTau φ hφ _) (hSupportedTau φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (lowerUnipotent2 p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ hRe5 hImPos11
    simp only [max_lt_iff] at hImPos11
    obtain ⟨⟨hY', h1⟩, hDivLtIm, hTransformedDivLtIm, hw'⟩ := hImPos11
    have hj : modularJ τ₁ ≠ modularJ τ₂ := by
      rw [← modular_j_smul_eq h' τ₁]
      exact modularJ_ne hw (mem_fdo_of_bounds hRe5 h1) hw'
    have hTransformedJNe : modularJ (lowerUnipotent2 p • τ₁) ≠ modularJ τ₂ := by
      rw [modular_j_smul_eq]
      exact hj
    have hCLtImProd : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp hDivLtIm
      nlinarith [le_abs_self C]
    have hCLtTransformedImProd : C < (lowerUnipotent2 p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (lowerUnipotent2 p • τ₁).im_pos).mp hTransformedDivLtIm
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [lowerUnipotent_map, LevelSubspace.one_mul2, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ hCLtTransformedImProd hTransformedJNe, hC _ _ hCLtImProd hj, H.modularRatio_adjugate_swap hF hφ _ τ₂, H.modularRatio_adjugate_swap hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - firstCuspOrder c ψ m₀ N₀ with hK
  have hPsiConsequence := isAdmissible_SL2Z_mul g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have hTauTwoIm : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine mem_fdo_of_bounds ?_ (by rw [hTauTwoIm]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := hDecay7 ψ hψ
  obtain ⟨C₂, hC₂⟩ := hDecay7 _ hPsiConsequence
  obtain ⟨Y, hY⟩ := H.exists_modularRatio_transform ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have hMNonneg : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have hHighStripJNe : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → modularJ τ₁ ≠ modularJ τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ hRe5 hImPos11
    simp only [hM, max_lt_iff] at hImPos11
    obtain ⟨⟨hY', hImLower⟩, hc1, hBound142⟩ := hImPos11
    refine ⟨Ne.symm (modularJ_ne (ModularGroup.fdo_subset_fd hτ₂)
      (mem_fdo_of_bounds hRe5 (by linarith)) (by rw [hTauTwoIm]; linarith)), ?_, ?_, hY', hImLower⟩
    · rw [hTauTwoIm]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp hBound142
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ hRe5 hImPos11
    obtain ⟨hj, hc1, hBound142, hY', -⟩ := hHighStripJNe τ₁ hRe5 hImPos11
    have hJNeTranslate : modularJ τ₁ ≠ modularJ (g • τ₂) := by
      rw [modular_j_smul_eq]
      exact hj
    rw [hC₂ _ _ hBound142 hJNeTranslate, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have hRegularityConsequence := eq_of_eq_near_cusp (hL _ hPsiConsequence (g • τ₂)) hq hMNonneg hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have hTauZeroIm : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have hTauZeroReBound : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨hTauZeroJNe, hc₀, -, -, hTauZeroCondition⟩ := hHighStripJNe τ₀ hTauZeroReBound (by rw [hTauZeroIm]; linarith)
  have e₁ := hRegularityConsequence (lowerUnipotent2 p • τ₀)
  rw [hinv _ hPsiConsequence, hinv _ hψ, hreg τ₀ hTauZeroReBound (by rw [hTauZeroIm]; linarith)] at e₁
  have hRPsiNeZero : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ hTauZeroJNe]
    refine modularRatio_ne_zero c ψ m₀ N₀ hTauZeroJNe fun a d ha₁ _ _ hd₂ heq => ?_
    rw [hTauTwoIm] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have hNormEqOfCancel := congrArg norm (mul_right_cancel₀ hRPsiNeZero e₁)
  rw [norm_zpow, norm_zpow, norm_qParam_eq2, norm_qParam_eq2,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at hNormEqOfCancel
  have hlt := im_lowerUnipotent_lt (p := p) τ₀ (by rw [hTauZeroIm]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at hNormEqOfCancel
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem IsAdmissibleData.firstCuspOrder_mul_left (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) :
    firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = firstCuspOrder c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : LevelSubspace p × Fin 2, (secondCuspOrder x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : LevelSubspace p × Fin 2 => (secondCuspOrder x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : LevelSubspace p × Fin 2 => (secondCuspOrder x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : LevelSubspace p, φ.IsAdmissible13 t → ∀ k, secondCuspOrder k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, hDecay7⟩ := H.homogeneous_expansion2 hF hp ht hA'
  exact firstCuspOrder_invariant hF H ht hψ g hn hb hR hDecay7

theorem IsAdmissibleData.modularRatio_smul_right (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularRatio c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.exists_modularRatio_transform ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.firstCuspOrder_mul_left hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem IsAdmissibleData.modularRatio_smul_left (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      modularRatio c ψ m₀ N₀ (g • τ₁) τ₂ = modularRatio c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have hProdSupported : (ψ * g.1.map ((↑) : ℤ → ZMod p)).IsAdmissible13 t := by
    exact hψ.right (by simp [det_map_SL2Z_eq_one2])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).adjugateMap =
      ψ.adjugateMap := by
    rw [LevelSubspace.adjugate_mul_right, LevelSubspace.left_mul_assoc, mul_adjugate, det_map_SL2Z_eq_one2, one_smul, LevelSubspace.one_mul2]
  obtain ⟨Y, hY⟩ := H.modularRatio_smul_right hF hp ht (isAdmissible_adjugate hProdSupported) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.modularRatio_adjugate_swap hF hψ, h, ← H.modularRatio_adjugate_swap hF hProdSupported]

end LargeGaloisImages.E
