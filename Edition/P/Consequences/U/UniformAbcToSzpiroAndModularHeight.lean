/- Reading edition
Derives Szpiro-type bounds of slope 6 + δ for the naive height of elliptic curves from
abc-style height inequalities, then deduces modular height bounds via a comparison with
log 1729.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma delta_ratio_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma delta_ratio_lt_fifth {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rearrange_height_inequality {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne'] at h
  nlinarith

private lemma delta_scale_identity {δ : ℝ} (hδ : 0 < δ) :
    (36 + 5 * δ) / 6 * (1 + δ / (36 + 5 * δ)) = 6 + δ := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  field_simp
  ring

private lemma log_abs_discr_nonneg11 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma jInv_div_ne_zero_one {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) :
    jInv2 W / 1728 ≠ 0 ∧ jInv2 W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => h6 ?_⟩
  rw [jInv2, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma naiveHeight_le_of_abc {F : Type} [Field F] [NumberField F] (hN : PointwiseAbcCurveHeightBound)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * logarithmicRadical2 x + c) :
    naiveCurveHeight2 W ≤ (6 + δ) * (logTameCond2 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply rearrange_height_inequality hδ
  exact hN F W _ c hW (delta_ratio_pos hδ) (delta_ratio_lt_fifth hδ) hB fun h4 h6 =>
    hx _ (jInv_div_ne_zero_one W hW h4 h6).1 (jInv_div_ne_zero_one W hW h4 h6).2

private lemma szpiro_bound_of_uniform (hN : PointwiseAbcCurveHeightBound) (hU : Uniform3) : DiscriminantJConductorBound := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hU _ (delta_ratio_pos hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max A 0, fun F _ _ hd W hW => ?_⟩
  have hD := log_abs_discr_nonneg11 F
  have hm : A ≤ max A 0 := le_max_left A 0
  have hm0 : 0 ≤ max A 0 := le_max_right A 0
  have hc : 0 ≤ max A 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg hm0 (by linarith)
  have h := naiveHeight_le_of_abc hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA F hd x hx0 hx1
    have h2 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right hm (by linarith)
    linarith
  have hScaleLe : 9 * (6 + δ) ≤ 9 * (6 + δ) * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma szpiro_discr_bound_of_uniform (hN : PointwiseAbcCurveHeightBound) (hU : UniformNumberFieldAbc) :
    SharpDiscriminantJConductorBound := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hU _ (delta_ratio_pos hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max C 0, fun F _ _ hd W hW => ?_⟩
  have hD : 0 ≤ log |(discr F : ℝ)| / d :=
    div_nonneg (log_abs_discr_nonneg11 F) (Nat.cast_nonneg d)
  have hm : C ≤ max C 0 := le_max_left C 0
  have hm0 : 0 ≤ max C 0 := le_max_right C 0
  have he : 0 < 1 + δ / (36 + 5 * δ) := by positivity
  have hc : 0 ≤ (1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0 := by positivity
  have h := naiveHeight_le_of_abc hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hC F hd x hx0 hx1
    rw [mul_add] at h1
    linarith
  have hk : (36 + 5 * δ) / 6 * ((1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0) =
      (6 + δ) * (log |(discr F : ℝ)| / d) + (36 + 5 * δ) / 6 * max C 0 := by
    rw [mul_add, ← mul_assoc, delta_scale_identity hδ]
  rw [hk] at h
  linarith

private lemma modular_bound_of_szpiro (hF : FaltingsHeightUpperComparison) (hS : DiscriminantJConductorBound) :
    FaltingsConductorBound := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(max A 0 + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have hD := log_abs_discr_nonneg11 F
  have h1 := hF F W hW
  have h2 := hA F hd W hW
  have hl : 0 ≤ log (1729 : ℝ) := Real.log_nonneg (by norm_num)
  have h3 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have h4 : log 1729 ≤ log 1729 * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma modular_discr_bound_of_szpiro (hF : FaltingsHeightUpperComparison) (hS : SharpDiscriminantJConductorBound) :
    SharpFaltingsConductorBound := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(C + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have h1 := hF F W hW
  have h2 := hC F hd W hW
  linarith

public theorem uniform_abc_implies_height_bounds : UniformCurveBoundsOfComparisons := by
  intro hN hF
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hS := szpiro_bound_of_uniform hN hU
    exact ⟨hS, modular_bound_of_szpiro hF hS⟩
  · have hS := szpiro_discr_bound_of_uniform hN hU
    exact ⟨hS, modular_discr_bound_of_szpiro hF hS⟩

end ArithmeticResults
