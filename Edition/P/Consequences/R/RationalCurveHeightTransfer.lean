/- Reading edition
Reduces nonsingular rational Weierstrass curves to primitive integral short models and
transfers height and torsion bounds using convergence of normalized naive heights.
-/

module
public import P.Consequences.C.CorollaryImplicationChains
import P.Consequences.F.FourthSixthPrimitiveReduction
import P.Consequences.R.RationalWeierstrassVariableChange
import P.Consequences.A.AffineRationalHeightStability

@[expose] public section

namespace ArithmeticResults

open Filter Topology WeierstrassCurve

private lemma exists_change_to_short_weierstrass (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = shortWeierstrassCurve A B := by
  have hUDivSixNe : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) hUDivSixNe, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have hC6Eq : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, shortWeierstrassCurve]; ring
  · simp only [variableChange_a₂, shortWeierstrassCurve, b₂]; ring
  · simp only [variableChange_a₃, shortWeierstrassCurve]; ring
  · simp only [variableChange_a₄, shortWeierstrassCurve, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, shortWeierstrassCurve, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, hC6Eq]; field_simp; ring

private lemma exists_primitive_short_model (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0) :
    ∃ A B : ℤ, shortDiscriminantFactor A B ≠ 0 ∧ IsFourthSixthPrimitive A B ∧
      ∃ C : VariableChange ℚ, C • W = shortWeierstrassCurve A B := by
  set denFour : ℕ := W.c₄.den
  set denSix : ℕ := W.c₆.den
  have hn : ((denFour * denSix : ℕ) : ℚ) ≠ 0 := by positivity
  have e₄ : W.c₄ * (denFour : ℚ) = W.c₄.num := Rat.mul_den_eq_num W.c₄
  have e₆ : W.c₆ * (denSix : ℚ) = W.c₆.num := Rat.mul_den_eq_num W.c₆
  set A₀ : ℤ := -27 * W.c₄.num * (denFour : ℤ) ^ 3 * (denSix : ℤ) ^ 4
  set B₀ : ℤ := -54 * W.c₆.num * (denFour : ℤ) ^ 6 * (denSix : ℤ) ^ 5
  have hA₀ : (A₀ : ℚ) = -27 * W.c₄ * ((denFour * denSix : ℕ) : ℚ) ^ 4 := by
    simp only [A₀]; push_cast
    linear_combination (27 * (denFour : ℚ) ^ 3 * (denSix : ℚ) ^ 4) * e₄
  have hB₀ : (B₀ : ℚ) = -54 * W.c₆ * ((denFour * denSix : ℕ) : ℚ) ^ 6 := by
    simp only [B₀]; push_cast
    linear_combination (54 * (denFour : ℚ) ^ 6 * (denSix : ℚ) ^ 5) * e₆
  have hDiscEq : (shortDiscriminantFactor A₀ B₀ : ℚ) = -136048896 * ((denFour * denSix : ℕ) : ℚ) ^ 12 * W.Δ := by
    simp only [shortDiscriminantFactor]; push_cast
    rw [hA₀, hB₀]
    push_cast
    linear_combination 78732 * ((denFour : ℚ) * denSix) ^ 12 * W.c_relation
  have hDiscNe : shortDiscriminantFactor A₀ B₀ ≠ 0 := by
    intro h
    have : (shortDiscriminantFactor A₀ B₀ : ℚ) = 0 := by exact_mod_cast h
    rw [hDiscEq] at this
    exact hΔ ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  obtain ⟨A, B, v, hv, hR, hAv, hBv2⟩ := exists_fourth_sixth_primitive_pair A₀ B₀ hDiscNe
  have hD : shortDiscriminantFactor A B ≠ 0 := by
    intro h
    apply hDiscNe
    rw [hAv, hBv2]
    simp only [shortDiscriminantFactor] at h ⊢
    linear_combination v ^ 12 * h
  refine ⟨A, B, hD, hR, exists_change_to_short_weierstrass W (u := (v : ℚ) / (denFour * denSix : ℕ))
    (div_ne_zero (by exact_mod_cast hv) hn) ?_ ?_⟩
  · have hACast : (A₀ : ℚ) = (v : ℚ) ^ 4 * A := by exact_mod_cast hAv
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hn)]
    linear_combination hACast - hA₀
  · have hBCast : (B₀ : ℚ) = (v : ℚ) ^ 6 * B := by exact_mod_cast hBv2
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hn)]
    linear_combination hBCast - hB₀

private lemma naive_height_diff_bounded_of_affine_x {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := affine_log_height_difference_bounded a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private lemma tendsto_height_of_affine_equiv (hL : CanonicalHeightConvergence) {W : WeierstrassCurve ℚ}
    {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0) (e : W.toAffine.Point ≃+ ShortCurvePoint A B) {a b : ℚ}
    (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (shortWeierstrassCurve A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonicalHeight4 (e P))) := by
  obtain ⟨C, hC⟩ := naive_height_diff_bounded_of_affine_x e ha he
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have hTendstoZero : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) hTendstoZero
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  simpa using (hL A B hD (e P)).sub hdiff

private lemma eq_naive_height_of_point_values {W : WeierstrassCurve ℚ} (h : W.toAffine.Point → ℝ) (h0 : h 0 = 0)
    (hs : ∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) :
    h = fun Q ↦ Q.naiveHeight := by
  funext Q
  match Q with
  | 0 =>
    rw [h0, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
  | .some x y hxy =>
    rw [hs, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs]

theorem height_torsion_transfer_of_convergence : UniformHeightBoundChain := by
  intro hL c t hc hHeightLower hHeightBound W hΔ
  obtain ⟨A, B, hD, hR, C, hC⟩ := exists_primitive_short_model W hΔ
  obtain ⟨e, a, b, ha, he⟩ : ∃ e : W.toAffine.Point ≃+ ShortCurvePoint A B, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (shortWeierstrassCurve A B).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h' := by
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W = W₂ →
        ∃ e : W.toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
            e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact exists_rational_point_equiv_affine_x W C
    exact key _ hC
  refine ⟨fun s hs ↦ ?_, fun h h0 hh P hP ↦ ?_⟩
  · have hcard := hHeightBound A B hD (s.map e.toEquiv.toEmbedding) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hQ
      simpa using e.toAddMonoidHom.isOfFinAddOrder (hs P hP))
    simpa using hcard
  · obtain rfl := eq_naive_height_of_point_values h h0 hh
    rw [(tendsto_height_of_affine_equiv hL hD e ha he P).limUnder_eq]
    have hnt : ¬ IsOfFinAddOrder (e P) := by
      intro h
      apply hP
      simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
    have hHeight := hHeightLower A B hD hR (e P) hnt
    have hLogTwo : Real.log 2 ≤ shortCurveHeight A B := Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ' : (1 / 2 : ℝ) ≤ shortCurveHeight A B := by linarith [Real.log_two_gt_d9]
    nlinarith

end ArithmeticResults
