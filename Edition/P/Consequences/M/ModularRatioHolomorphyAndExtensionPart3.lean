/- Reading edition
Establishes holomorphy of discriminant twists and the numerator of a modular ratio, then
extends an identity from a high cusp region to all points with large imaginary product.
-/

module
public import P.Consequences.N.NormalizedProductAnalyticityPart3
public import P.Consequences.B.BivariateModularJDifferenceExpansionPart3
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem mdiff_j : MDiff modularJ :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private theorem exists_j_ne (a : ℂ) : ∃ τ : ℍ, modularJ τ ≠ a := by
  obtain ⟨δ, hδ, hj⟩ := j_separates_small_distinct_q
  set x : ℝ := min δ (1 / 2) with hx
  have hx0 : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ₁, h₁⟩ := exists_qParam_eq_of_pos_lt_one one_pos hx0 hx1
  obtain ⟨τ₂, h₂⟩ := exists_qParam_eq_of_pos_lt_one one_pos (half_pos hx0) (by linarith)
  have hNonzero : modularJ τ₁ ≠ modularJ τ₂ := by
    refine hj τ₁ τ₂ ?_ ?_ ?_
    · rw [h₁, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact min_le_left _ _
    · rw [h₂, Complex.norm_real, Real.norm_of_nonneg (half_pos hx0).le]
      linarith [min_le_left δ (1 / 2)]
    · rw [h₁, h₂]
      intro h
      have := Complex.ofReal_injective h
      linarith
  by_cases h : modularJ τ₁ = a
  · exact ⟨τ₂, fun h' => hNonzero (h.trans h'.symm)⟩
  · exact ⟨τ₁, h⟩

private theorem mdiff_discriminant_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex ((a : ℂ) * τ + b)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hz ⊢
    positivity
  refine (hΔ.comp (by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b).differentiableOn
    hmaps).congr fun z hz => ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  rfl

private theorem mdiff_discriminantTwist2 (k : Fin 2) (ψ : ModMatrix p) : MDiff (discriminantTwist k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ψ 1 0 = 0
  · have e : discriminantTwist k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((p : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) := by
      funext τ
      simp [discriminantTwist, h]
    rw [e]
    exact mdiff_discriminant_affine hp 0
  · set n : ℕ := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hn
    have e : discriminantTwist k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((1 / p : ℝ) : ℂ) * τ + ((n / p : ℝ) : ℂ))) := by
      funext τ
      simp only [discriminantTwist, h, ite_false, hn]
      congr 2
      push_cast
      ring
    rw [e]
    exact mdiff_discriminant_affine (by positivity) _

private noncomputable def modularRatioNumerator (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * normalizedProduct c ψ m₀ τ₁ τ₂ ^ 24 *
    (discriminantTwist 0 ψ τ₁ * discriminantTwist 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀

private theorem modular_ratio_eq_div_j_diff_pow (τ₁ τ₂ : ℍ) : modularRatio c ψ m₀ N₀ τ₁ τ₂ =
    modularRatioNumerator c ψ m₀ N₀ τ₁ τ₂ / (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ := rfl

private theorem differentiableOn_numerator_left {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => normalizedProduct c ψ m₀ (ofComplex z) w) U) :
    DifferentiableOn ℂ (fun z => modularRatioNumerator c ψ m₀ N₀ (ofComplex z) w) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_discriminantTwist2 (p := p) 0 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    (((hL.mul (differentiableOn_const _)).div (hΔ.mul (differentiableOn_const _))
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem differentiableOn_numerator_right {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => normalizedProduct c ψ m₀ w (ofComplex z)) U) :
    DifferentiableOn ℂ (fun z => modularRatioNumerator c ψ m₀ N₀ w (ofComplex z)) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_discriminantTwist2 (p := p) 1 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    ((((differentiableOn_const _).mul hL).div ((differentiableOn_const _).mul hΔ)
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem eq_div_pow_of_eq_high {B Y : ℝ} (hB : 0 ≤ B) {r n d : ℂ → ℂ} {e : ℤ}
    (hr : DifferentiableOn ℂ r {z | B < z.im}) (hn : DifferentiableOn ℂ n {z | B < z.im})
    (hd : DifferentiableOn ℂ d {z | 0 < z.im}) (hExistsNonzero5 : ∃ z : ℂ, 0 < z.im ∧ d z ≠ 0)
    (h : ∀ z : ℂ, B < z.im → Y < z.im → d z ≠ 0 → r z = n z / d z ^ e)
    {z : ℂ} (hz : B < z.im) (hDenomNeZero14 : d z ≠ 0) : r z = n z / d z ^ e := by
  set U : Set ℂ := {z | B < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hStripSubset : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_le_of_lt hB hz
  have key : ∀ z : ℂ, d z ≠ 0 →
      (r z = n z / d z ^ e ↔ r z * d z ^ e.toNat - n z * d z ^ (-e).toNat = 0) := by
    intro z hz
    have hA : d z ^ e.toNat ≠ 0 := pow_ne_zero _ hz
    have hB' : d z ^ (-e).toNat ≠ 0 := pow_ne_zero _ hz
    have he : d z ^ e = d z ^ e.toNat / d z ^ (-e).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]
    rw [he, eq_div_iff (div_ne_zero hA hB'), ← mul_div_assoc, div_eq_iff hB', sub_eq_zero]
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, d z ≠ 0 := by
    intro z₀ hz₀
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h0 := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (hStripSubset hz₀) (hcon.mono fun z hz => not_not.mp hz)
    obtain ⟨z₁, hz₁, hNonzero⟩ := hExistsNonzero5
    exact hNonzero (h0 hz₁)
  set G : ℂ → ℂ := fun z => r z * d z ^ e.toNat - n z * d z ^ (-e).toNat with hG
  have hdU : DifferentiableOn ℂ d U := hd.mono hStripSubset
  have hGDiff : DifferentiableOn ℂ G U := (hr.mul (hdU.pow _)).sub (hn.mul (hdU.pow _))
  set z₀ : ℂ := ((max B Y + 1 : ℝ) : ℂ) * Complex.I with hzZeroDef
  have hzIm : z₀.im = max B Y + 1 := by simp [hzZeroDef]
  have hz₀ : z₀ ∈ U := by
    change B < z₀.im
    rw [hzIm]
    linarith [le_max_left B Y]
  have hEventZero : ∀ᶠ w in 𝓝[≠] z₀, G w = 0 := by
    have hV : {w : ℂ | max B Y < w.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by change max B Y < z₀.im; rw [hzIm]; linarith)
    filter_upwards [hiso z₀ hz₀, mem_nhdsWithin_of_mem_nhds hV] with w hw hwV
    exact (key w hw).mp (h w (lt_of_le_of_lt (le_max_left _ _) hwV)
      (lt_of_le_of_lt (le_max_right _ _) hwV) hw)
  have h0 := (hGDiff.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt B).isPreconnected hz₀ hEventZero.frequently
  exact (key z hDenomNeZero14).mpr (h0 hz)

private theorem ofComplex_im_eq {z : ℂ} (hz : 0 < z.im) : (ofComplex z).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem IsAdmissibleData.eq_modularRatio_of_large_im_product (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    {R : ℍ → ℍ → ℂ} (h₁ : ∀ τ₂, MDiff fun τ₁ => R τ₁ τ₂) (h₂ : ∀ τ₁, MDiff (R τ₁))
    (hY : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
      R τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂) :
    ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
      R τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨C₁, hC₁⟩ := H.differentiableOn_normalized_left hψ
  obtain ⟨C₂, hC₂⟩ := H.differentiableOn_normalized_right hψ
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have hCNonneg : 0 ≤ C := le_max_right _ _
  have hCOneLeC : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCTwoLeC : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hj := UpperHalfPlane.mdifferentiable_iff.mp mdiff_j
  have step : ∀ τ₁ τ₂ : ℍ, Y < τ₂.im → C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
      R τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
    intro τ₁ τ₂ hFirstIm hτ hNonzero
    have hy := τ₂.im_pos
    have hB : 0 ≤ C / τ₂.im := div_nonneg hCNonneg hy.le
    have hreg : ∀ z : ℂ, C / τ₂.im < z.im ↔ C < z.im * τ₂.im := fun z => div_lt_iff₀ hy
    have hStripSubset : {z : ℂ | C / τ₂.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
      fun z hz => lt_of_le_of_lt hB hz
    have hS : DifferentiableOn ℂ (fun z => normalizedProduct c ψ m₀ (ofComplex z) τ₂)
        {z | C / τ₂.im < z.im} :=
      (hC₁ τ₂).mono fun z hz => lt_of_le_of_lt hCOneLeC ((hreg z).mp hz)
    have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₁ τ₂)).mono hStripSubset
    have hd : DifferentiableOn ℂ (fun z => modularJ (ofComplex z) - modularJ τ₂) {z | 0 < z.im} :=
      hj.sub (differentiableOn_const _)
    obtain ⟨τ₀, hDetNe65⟩ := exists_j_ne (modularJ τ₂)
    have key := eq_div_pow_of_eq_high (Y := Y) (e := jExponent c ψ m₀) hB hr
      (differentiableOn_numerator_left (N₀ := N₀) hStripSubset τ₂ hS) hd
      ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr hDetNe65⟩
      (fun z hImGtBound hImPos13 hDenomNeZero14 => by
        have hImPosZ : 0 < z.im := lt_of_le_of_lt hB hImGtBound
        have := hY (ofComplex z) τ₂ (by rwa [ofComplex_im_eq hImPosZ]) hFirstIm (sub_ne_zero.mp hDenomNeZero14)
        simpa only [Function.comp_apply, modular_ratio_eq_div_j_diff_pow] using this)
      (z := τ₁) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr hNonzero)
    simpa only [Function.comp_apply, ofComplex_apply, modular_ratio_eq_div_j_diff_pow] using key
  refine ⟨C, fun τ₁ τ₂ hτ hNonzero => ?_⟩
  have hy := τ₁.im_pos
  have hB : 0 ≤ C / τ₁.im := div_nonneg hCNonneg hy.le
  have hreg : ∀ z : ℂ, C / τ₁.im < z.im ↔ C < τ₁.im * z.im := fun z => div_lt_iff₀' hy
  have hStripSubset : {z : ℂ | C / τ₁.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => lt_of_le_of_lt hB hz
  have hS : DifferentiableOn ℂ (fun z => normalizedProduct c ψ m₀ τ₁ (ofComplex z))
      {z | C / τ₁.im < z.im} :=
    (hC₂ τ₁).mono fun z hz => lt_of_le_of_lt hCTwoLeC ((hreg z).mp hz)
  have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₂ τ₁)).mono hStripSubset
  have hd : DifferentiableOn ℂ (fun z => modularJ τ₁ - modularJ (ofComplex z)) {z | 0 < z.im} :=
    (differentiableOn_const _).sub hj
  obtain ⟨τ₀, hDetNe65⟩ := exists_j_ne (modularJ τ₁)
  have key := eq_div_pow_of_eq_high (Y := Y) (e := jExponent c ψ m₀) hB hr
    (differentiableOn_numerator_right (N₀ := N₀) hStripSubset τ₁ hS) hd
    ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr (Ne.symm hDetNe65)⟩
    (fun z hImGtBound hImPos13 hDenomNeZero14 => by
      have hImPosZ : 0 < z.im := lt_of_le_of_lt hB hImGtBound
      have := step τ₁ (ofComplex z) (by rwa [ofComplex_im_eq hImPosZ])
        (by rw [ofComplex_im_eq hImPosZ]; exact (hreg z).mp hImGtBound) (sub_ne_zero.mp hDenomNeZero14)
      simpa only [Function.comp_apply, modular_ratio_eq_div_j_diff_pow] using this)
    (z := τ₂) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr hNonzero)
  simpa only [Function.comp_apply, ofComplex_apply, modular_ratio_eq_div_j_diff_pow] using key

end ArithmeticResults
