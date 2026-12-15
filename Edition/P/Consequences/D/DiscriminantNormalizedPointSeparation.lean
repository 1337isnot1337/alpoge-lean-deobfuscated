/- Reading edition
Uses discriminant-normalized valuations and tangent and secant formulas to show that
sufficiently close affine points satisfying the stated local bounds coincide.
-/

module

public import P.Consequences.T.TorsionValuationAndInertiaReduction
public import P.Consequences.L.LocalDenominatorBoundEllipticPoints

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve

section MainProof2

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def normalizedValuation (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma normalized_valuation_mul (k l : ℕ) (a b : K) :
    normalizedValuation v D (k + l) (a * b) = normalizedValuation v D k a * normalizedValuation v D l b := by
  simp only [normalizedValuation, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma normalized_valuation_unit_mul (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    normalizedValuation v D k (u * a) = normalizedValuation v D k a := by
  simp only [normalizedValuation, map_mul, hu, one_mul]

private lemma normalized_valuation_neg (k : ℕ) (a : K) : normalizedValuation v D k (-a) = normalizedValuation v D k a := by
  simp only [normalizedValuation, Valuation.map_neg]

private lemma normalized_valuation_mono (k : ℕ) {a b : K} (h : v a ≤ v b) :
    normalizedValuation v D k a ≤ normalizedValuation v D k b := by
  simp only [normalizedValuation, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma normalized_add_le_max (k : ℕ) (a b : K) :
    normalizedValuation v D k (a + b) ≤ max (normalizedValuation v D k a) (normalizedValuation v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (normalized_valuation_mono v D k h)
  · exact le_max_of_le_right (normalized_valuation_mono v D k h)

private lemma normalized_add_eq_left_of_lt (k : ℕ) {a b : K} (h : normalizedValuation v D k b < normalizedValuation v D k a) :
    normalizedValuation v D k (a + b) = normalizedValuation v D k a := by
  have hvLt : v b < v a := not_le.mp fun hc => absurd (normalized_valuation_mono v D k hc) (not_le.mpr h)
  rw [normalizedValuation, v.map_add_eq_of_lt_left hvLt, normalizedValuation]

private lemma normalized_add_le_one {k : ℕ} {a b : K} (ha : normalizedValuation v D k a ≤ 1)
    (hb : normalizedValuation v D k b ≤ 1) : normalizedValuation v D k (a + b) ≤ 1 :=
  (normalized_add_le_max v D k a b).trans (max_le ha hb)

private lemma normalized_add_lt_one {k : ℕ} {a b : K} (ha : normalizedValuation v D k a < 1)
    (hb : normalizedValuation v D k b < 1) : normalizedValuation v D k (a + b) < 1 :=
  (normalized_add_le_max v D k a b).trans_lt (max_lt ha hb)

private lemma normalized_sub_le_one {k : ℕ} {a b : K} (ha : normalizedValuation v D k a ≤ 1)
    (hb : normalizedValuation v D k b ≤ 1) : normalizedValuation v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact normalized_add_le_one v D ha (by rwa [normalized_valuation_neg])

private lemma normalized_sub_lt_one {k : ℕ} {a b : K} (ha : normalizedValuation v D k a < 1)
    (hb : normalizedValuation v D k b < 1) : normalizedValuation v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact normalized_add_lt_one v D ha (by rwa [normalized_valuation_neg])

private lemma normalized_mul_le_one {k l : ℕ} {a b : K} (ha : normalizedValuation v D k a ≤ 1)
    (hb : normalizedValuation v D l b ≤ 1) : normalizedValuation v D (k + l) (a * b) ≤ 1 := by
  rw [normalized_valuation_mul]
  exact mul_le_one' ha hb

private lemma normalized_mul_lt_one_of_left {k l : ℕ} {a b : K} (ha : normalizedValuation v D k a < 1)
    (hb : normalizedValuation v D l b ≤ 1) : normalizedValuation v D (k + l) (a * b) < 1 := by
  rw [normalized_valuation_mul]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma one_lt_right_of_product_not_lt {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬normalizedValuation v D (k + l) c < 1) (ha : normalizedValuation v D k a < 1) :
    1 < normalizedValuation v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (normalized_mul_lt_one_of_left v D ha (not_lt.mp hb))

private lemma normalized_le_one_of_pow_le {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : normalizedValuation v D k a ≤ 1 := by
  rw [normalizedValuation, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma normalized_lt_one_of_pow_lt {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : normalizedValuation v D k a < 1 := by
  rw [normalizedValuation, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma lt_valuation_pow_six_of_normalized (hD : D ≠ 0) {a : K} (h : 1 < normalizedValuation v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma normalized_twelve_eq_one (hD : D ≠ 0) {a : K} (ha : v a = D) :
    normalizedValuation v D 12 a = 1 := by
  rw [normalizedValuation, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma eq_one_of_mul_eq_one_of_le_one {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma valuation_two_pow_mul_three_pow (hValTwo6 : v 2 = 1) (hValThree4 : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, hValTwo6, hValThree4, one_pow, one_mul]

end MainProof2

section CurveCells

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma transformed_weierstrass_equation {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma normalized_x_sq_sub_c4_not_lt_one (W : WeierstrassCurve K) (hValTwo6 : v 2 = 1)
    (hValThree4 : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : normalizedValuation v (v W.Δ) 4 W.c₄ ≤ 1)
    (hCSixNorm : normalizedValuation v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : normalizedValuation v (v W.Δ) 2 X ≤ 1)
    (hY : normalizedValuation v (v W.Δ) 3 Y < 1) : ¬normalizedValuation v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have hDeltaIdentity : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := hValTwo6
  have hVal432 : v (432 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 4 3
    norm_num at this
    exact this
  have hVal3456 : v (3456 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 7 3
    norm_num at this
    exact this
  have hh : normalizedValuation v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine normalized_sub_le_one v _ (normalized_sub_le_one v _ ?_ ?_) ?_
    · exact normalized_mul_le_one v _ (k := 4) (l := 4) hc₄ (normalized_mul_le_one v _ hX hX)
    · exact normalized_mul_le_one v _ (k := 6) (l := 2) hCSixNorm hX
    · rw [normalized_valuation_unit_mul v _ 8 h2]
      exact normalized_mul_le_one v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : normalizedValuation v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    normalized_mul_lt_one_of_left v _ (k := 4) (l := 8) hg hh
  have hB : normalizedValuation v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [normalized_valuation_unit_mul v _ 12 hVal432]
    refine normalized_mul_lt_one_of_left v _ (k := 6) (l := 6)
      (normalized_mul_lt_one_of_left v _ (k := 3) (l := 3) hY hY.le) ?_
    exact normalized_sub_le_one v _ (normalized_mul_le_one v _ (k := 4) (l := 2) hc₄ hX) hCSixNorm
  have hC := normalized_sub_lt_one v _ hA hB
  rw [← hDeltaIdentity, normalized_valuation_unit_mul v _ 12 hVal3456, normalized_twelve_eq_one v _ hD rfl] at hC
  exact lt_irrefl _ hC

end CurveCells

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma one_lt_normalized_tangent_slope (W : WeierstrassCurve K) (hValTwo6 : v 2 = 1) (hValThree4 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : normalizedValuation v (v W.Δ) 4 W.c₄ ≤ 1)
    (hCSixNorm : normalizedValuation v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : normalizedValuation v (v W.Δ) 2 X ≤ 1)
    (hY : normalizedValuation v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < normalizedValuation v (v W.Δ) 1 Λ := by
  have hVal24 : v (24 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 3 1
    norm_num at this
    exact this
  exact one_lt_right_of_product_not_lt v _ (k := 3) (l := 1) hΛ
    (normalized_x_sq_sub_c4_not_lt_one v W hValTwo6 hValThree4 hD hc₄ hCSixNorm hXY hX hY)
    (by rw [normalized_valuation_unit_mul v _ 3 hVal24]; exact hY)

private lemma one_lt_normalized_secant_slope (W : WeierstrassCurve K) (hValTwo6 : v 2 = 1) (hValThree4 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : normalizedValuation v (v W.Δ) 4 W.c₄ ≤ 1)
    (hCSixNorm : normalizedValuation v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (hCurveFirst : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (hCurveSecond : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : normalizedValuation v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : normalizedValuation v (v W.Δ) 2 X₂ ≤ 1)
    (hX : normalizedValuation v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : normalizedValuation v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (hNonzero : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < normalizedValuation v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 2 1
    norm_num at this
    exact this
  have hVal36 : v (36 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 2 2
    norm_num at this
    exact this
  by_cases hYNe11 : normalizedValuation v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hNonzero) ?_
      linear_combination hCurveSecond - hCurveFirst + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬normalizedValuation v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [normalized_valuation_unit_mul v _ 4 hValThree4]
      exact normalized_x_sq_sub_c4_not_lt_one v W hValTwo6 hValThree4 hD hc₄ hCSixNorm hCurveFirst hX₁ hYNe11
    have hB : normalizedValuation v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine normalized_mul_lt_one_of_left v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, normalized_valuation_neg]
        exact hX
      · exact normalized_add_le_one v _ hX₂ (by rw [normalized_valuation_unit_mul v _ 2 hValTwo6]; exact hX₁)
    have hNormNotLt : ¬normalizedValuation v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, normalized_add_eq_left_of_lt v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact one_lt_right_of_product_not_lt v _ (k := 3) (l := 1) hN hNormNotLt
      (by rw [normalized_valuation_unit_mul v _ 3 hVal36]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have hNotSmall3 : ¬normalizedValuation v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [normalized_valuation_unit_mul v _ 3 h12, hsum, normalized_add_eq_left_of_lt           v _ 3, normalized_valuation_unit_mul v _ 3 hValTwo6]
      · exact hYNe11
      · rw [normalized_valuation_neg, normalized_valuation_unit_mul v _ 3 hValTwo6]
        exact hY.trans_le (not_lt.mp hYNe11)
    exact one_lt_right_of_product_not_lt v _ (k := 2) (l :=                 1) hΛ hNotSmall3 hX

end Slope

section WeierstrassLemmas

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma one_lt_normalized_difference_x (W : WeierstrassCurve K) (hValTwo6 : v 2 = 1) (hValThree4 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : normalizedValuation v (v W.Δ) 4 W.c₄ ≤ 1)
    (hCSixNorm : normalizedValuation v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : normalizedValuation v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : normalizedValuation v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : normalizedValuation v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : normalizedValuation v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (hNonzero : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < normalizedValuation v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := valuation_two_pow_mul_three_pow v hValTwo6 hValThree4 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < normalizedValuation v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := normalized_valuation_mul v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have hNotSmall3 : 1 < normalizedValuation v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [normalized_valuation_unit_mul v _ 2 hValThree4, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, normalized_add_eq_left_of_lt v _ 2]
    · exact hNotSmall3
    · rw [normalized_valuation_neg]
      exact (normalized_add_le_one v _ hX₁ hX₂).trans_lt hNotSmall3
  have hS₁ := transformed_weierstrass_equation h₁
  have hS₂ := transformed_weierstrass_equation h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => hNonzero ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have hYNe11 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact hYNe11 (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine one_lt_normalized_tangent_slope v W hValTwo6 hValThree4 hD hc₄ hCSixNorm hS₁ hX₁ ?_ ?_
    · have hYDiff : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [hYDiff, normalized_valuation_unit_mul v _ 3 hValTwo6] at hY
      exact hY
    · simp only [b₂, b₄, c₄]
      linear_combination (-48) * hℓ
  · have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (x₁ - x₂) =
        y₁ - W.toAffine.negY x₂ y₂ := by
      rw [Affine.slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ
    have hne' : 12 * x₁ + W.b₂ ≠ 12 * x₂ + W.b₂ := by
      intro h0
      have hTwelveNe : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ hTwelveNe (by linear_combination h0))
    have hXDiff : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have hYSumDiff : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine one_lt_normalized_secant_slope v W hValTwo6 hValThree4 hD hc₄ hCSixNorm hS₁ hS₂ hX₁ hX₂ (by rwa [hXDiff])
      (by rwa [hYSumDiff]) hne' ?_
    linear_combination (-24) * hℓ

end WeierstrassLemmas

private theorem point_separation_of_auxiliary (hI : TorsionCoordinateValuationBounds) :
    TorsionCoordinateSeparation := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp hValP hc₄ hP₁ hP₂ hX hY
  classical
  by_contra hNonzero
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have hSixLe : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have hpLe : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have hTwoLe : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have hThreeLe : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have hSixEq : w.valuation L (6 : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one hSixLe hpLe (by rw [← map_mul]; exact hValP)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, hSixEq]
  have hValTwo6 : w.valuation L (2 : L) = 1 := eq_one_of_mul_eq_one_of_le_one hTwoLe hThreeLe h23
  have hValThree4 : w.valuation L (3 : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one hThreeLe hTwoLe (by rw [mul_comm]; exact h23)
  have h1728 : w.valuation L (1728 : L) = 1 := by
    have := valuation_two_pow_mul_three_pow (w.valuation L) hValTwo6 hValThree4 6 3
    norm_num at this
    exact this
  have hC4Norm : normalizedValuation (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    normalized_le_one_of_pow_le _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have hC6Norm : normalizedValuation (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine normalized_le_one_of_pow_le _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h1728, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp hValP hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp hValP hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp hValP hc₄ hQ
  refine (not_lt.mpr hX₃) (lt_valuation_pow_six_of_normalized _ _ hD ?_)
  exact one_lt_normalized_difference_x (w.valuation L) W hValTwo6 hValThree4 hD hC4Norm hC6Norm h₁.1 h₂.1
    (normalized_le_one_of_pow_le _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (normalized_le_one_of_pow_le _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (normalized_lt_one_of_pow_lt _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (normalized_lt_one_of_pow_lt _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) hNonzero

theorem local_affine_point_separation : TorsionCoordinateSeparation :=
  point_separation_of_auxiliary local_denominator_bound

end ArithmeticResults
