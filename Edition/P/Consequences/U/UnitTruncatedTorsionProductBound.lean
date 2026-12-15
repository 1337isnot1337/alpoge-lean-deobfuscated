/- Reading edition
Uses closure of points with large x-coordinate under addition to bound the normalized
torsion product when every multiple has truncated x-size one and p ≥ 5.
-/

module

public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abs_add_eq_left_of_lt2 (hWitness : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((hWitness a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have h1 := hWitness (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  exact absurd h1 (not_le.mpr (max_lt hlt h))

private lemma abs_add_lt_of_lt (hWitness : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (hWitness a b).trans_lt (max_lt ha hb)

private lemma add_le2 (hWitness : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c)
    (hb : v b ≤ c) : v (a + b) ≤ c :=
  (hWitness a b).trans (max_le ha hb)

private lemma natCast_le_one4 (hWitness : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact add_le2 hWitness ih (by simp)

private lemma abs_two_eq_one_of_prime_small (hWitness : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (hFifth : 5 ≤ p)
    (hvp : v (p : K) < 1) : v (2 : K) = 1 := by
  have hTwoLe2 : v (2 : K) ≤ 1 := by simpa using natCast_le_one4 hWitness (K := K) 2
  refine le_antisymm hTwoLe2 ?_
  by_contra h2
  push Not at h2
  obtain ⟨m, hm⟩ : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : (1 : K) = p + -(2 * m) := by rw [hm]; push_cast; ring
  have hlt : v (1 : K) < 1 := by
    rw [h1]
    refine abs_add_lt_of_lt hWitness hvp ?_
    rw [AbsoluteValue.map_neg, map_mul]
    have hm1 := natCast_le_one4 hWitness (K := K) m
    have hPow20 : 0 ≤ v (2 : K) := v.nonneg _
    nlinarith
  simp at hlt

private lemma sub_negY_sq_eq_two_cubic {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y) ^ 2 = importedTwoCubic W x := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY, importedTwoCubic, b₂, b₄, b₆]
  linear_combination 4 * h

private lemma abs_discriminant_eq_abs_b8 (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K} (hN : LocalBInvariantConditions v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨hb2, hProductEstimate, hLeMul, hbEightVal, hbEightNe2⟩ := hN
  have h0 : 0 < v W.b₈ := v.pos hbEightNe2
  have h4 : 0 ≤ v W.b₄ := v.nonneg _
  have h6 : 0 ≤ v W.b₆ := v.nonneg _
  have hvEight2 : v (8 : K) ≤ 1 := by simpa using natCast_le_one4 hWitness (K := K) 8
  have hvTwentySeven : v (27 : K) ≤ 1 := by simpa using natCast_le_one4 hWitness (K := K) 27
  have hNineBound2 : v (9 : K) ≤ 1 := by simpa using natCast_le_one4 hWitness (K := K) 9
  have hAuxBound : 0 ≤ v (8 : K) := v.nonneg _
  have hPow27 : 0 ≤ v (27 : K) := v.nonneg _
  have hGrowth : 0 ≤ v (9 : K) := v.nonneg _
  have hsq : v W.b₈ ^ 2 < v W.b₈ := by nlinarith
  have hbFourCubeLe : v W.b₄ ^ 3 ≤ v W.b₈ ^ 2 := by
    calc v W.b₄ ^ 3 ≤ v W.b₈ ^ 3 := by gcongr
      _ ≤ v W.b₈ ^ 2 := pow_le_pow_of_le_one h0.le hbEightVal.le (by norm_num)
  rw [Δ, show -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆ =
      -(W.b₂ ^ 2 * W.b₈) + (-(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) + 9 * W.b₂ * W.b₄ * W.b₆) by ring]
  rw [abs_add_eq_left_of_lt2 hWitness]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
    refine abs_add_lt_of_lt hWitness (abs_add_lt_of_lt hWitness ?_ ?_) ?_
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      nlinarith [pow_nonneg h4 3]
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      have : v W.b₆ ^ 2 ≤ v W.b₈ ^ 2 := by gcongr
      nlinarith [pow_nonneg h6 2]
    · rw [map_mul, map_mul, map_mul, hb2, mul_one]
      have : v W.b₄ * v W.b₆ ≤ v W.b₈ ^ 2 := by rw [sq]; exact mul_le_mul hProductEstimate hLeMul h6 h0.le
      nlinarith [mul_nonneg h4 h6]

private lemma abs_two_cubic_of_large_x (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {x : K} (hx : 1 < v x) :
    v (importedTwoCubic W x) = v x ^ 3 := by
  obtain ⟨hb2, hProductEstimate, hLeMul, hbEightVal, -⟩ := id hN
  have h4 : v (4 : K) = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hFourBound6 : v W.b₄ < 1 := hProductEstimate.trans_lt hbEightVal
  have hbSixLt : v W.b₆ < 1 := hLeMul.trans_lt hbEightVal
  have hLowerBound28 : 0 ≤ v W.b₄ := v.nonneg _
  have hx2 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 2 := by nlinarith
  unfold importedTwoCubic
  rw [add_assoc, add_assoc, abs_add_eq_left_of_lt2 hWitness]
  · rw [map_mul, map_pow, h4, one_mul]
  · rw [map_mul, map_pow, h4, one_mul]
    refine abs_add_lt_of_lt hWitness ?_ (abs_add_lt_of_lt hWitness ?_ ?_)
    · rw [map_mul, map_pow, hb2, one_mul]
      exact hx2
    · rw [map_mul, map_mul, h2, one_mul]
      nlinarith
    · nlinarith

private lemma large_double_x_of_small_two_cubic (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) (hx : v x = 1) (hψ : v (importedTwoCubic W x) < 1) :
    1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  obtain ⟨-, hProductEstimate, hLeMul, hbEightVal, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  have hPsiNonneg : importedTwoCubic W x ≠ 0 := by
    rw [← sub_negY_sq_eq_two_cubic h.1]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / importedTwoCubic W x)
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = 1 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [abs_add_eq_left_of_lt2 hWitness] <;> rw [map_pow, hx, one_pow]
    rw [AbsoluteValue.map_neg]
    refine abs_add_lt_of_lt hWitness (abs_add_lt_of_lt hWitness ?_ ?_) hbEightVal
    · rw [map_mul, map_pow, hx, one_pow, mul_one]
      exact hProductEstimate.trans_lt hbEightVal
    · rw [map_mul, map_mul, h2, hx, one_mul, mul_one]
      exact hLeMul.trans_lt hbEightVal
  rw [map_div₀, hnum, one_lt_div (v.pos hPsiNonneg)]
  exact hψ

private lemma double_zero_or_large_x (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : 1 < v x) :
    Affine.Point.some x y h + Affine.Point.some x y h = 0 ∨
      1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  by_cases hy : y = W.toAffine.negY x y
  · exact Or.inl (Affine.Point.add_self_of_Y_eq hy)
  right
  obtain ⟨-, hProductEstimate, hLeMul, hbEightVal, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / importedTwoCubic W x)
  have hx0 : 0 < v x := by linarith
  have hx2 : v x ^ 2 < v x ^ 4 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 4 := by nlinarith
  have hLowerBound28 : 0 ≤ v W.b₄ := v.nonneg _
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [abs_add_eq_left_of_lt2 hWitness] <;> rw [map_pow]
    rw [AbsoluteValue.map_neg]
    refine abs_add_lt_of_lt hWitness (abs_add_lt_of_lt hWitness ?_ ?_) (by nlinarith)
    · rw [map_mul, map_pow]
      nlinarith
    · rw [map_mul, map_mul, h2, one_mul]
      have hbSixLt : v W.b₆ < 1 := hLeMul.trans_lt hbEightVal
      nlinarith [v.nonneg W.b₆]
  rw [map_div₀, hnum, abs_two_cubic_of_large_x hWitness hN h2 hx,
    show v x ^ 4 = v x * v x ^ 3 by ring, mul_div_cancel_right₀ _ (by positivity)]
  exact hx

private lemma large_root_of_x_sum_product (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {x₁ x₂ monomialOf originalWittFamily : K} (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂)
    (hsum : (originalWittFamily + monomialOf) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆)
    (hProdBound : monomialOf * originalWittFamily * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) :
    1 < v monomialOf := by
  obtain ⟨hb2, hProductEstimate, hLeMul, hbEightVal, -⟩ := id hN
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set r₁ := v x₁ with hr₁
  set r₂ := v x₂ with hr₂
  have hR : v (x₁ + x₂) ≤ max r₁ r₂ := hWitness x₁ x₂
  have hD : v (x₁ - x₂) ≤ max r₁ r₂ := by
    rw [sub_eq_add_neg]
    exact (hWitness _ _).trans (by rw [AbsoluteValue.map_neg])
  have hPos2 : 1 < max r₁ r₂ := lt_max_of_lt_left hx₁
  have hrAux8 : max r₁ r₂ < r₁ * r₂ := max_lt (by nlinarith) (by nlinarith)
  have hsq : r₁ * r₂ < (r₁ * r₂) ^ 2 := by nlinarith
  have hFourBound6 : v W.b₄ < 1 := hProductEstimate.trans_lt hbEightVal
  have hbSixLt : v W.b₆ < 1 := hLeMul.trans_lt hbEightVal
  have hLowerBound28 : 0 ≤ v W.b₄ := v.nonneg _
  have hbSixNonneg : 0 ≤ v W.b₆ := v.nonneg _
  have hs0 : 0 ≤ v (x₁ + x₂) := v.nonneg _
  have hG : v (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) = (r₁ * r₂) ^ 2 := by
    rw [show x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ =
      (x₁ * x₂) ^ 2 + -(W.b₄ * x₁ * x₂ + W.b₆ * (x₁ + x₂) + W.b₈) by ring]
    rw [abs_add_eq_left_of_lt2 hWitness] <;> rw [map_pow, map_mul]
    rw [AbsoluteValue.map_neg]
    refine abs_add_lt_of_lt hWitness (abs_add_lt_of_lt hWitness ?_ ?_) (by nlinarith)
    · rw [map_mul, map_mul]
      have : v W.b₄ * r₁ * r₂ ≤ 1 * r₁ * r₂ := by gcongr
      nlinarith
    · rw [map_mul]
      have : v W.b₆ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
  have hA : v (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ≤
      r₁ * r₂ * max r₁ r₂ := by
    have hOneBound4 : r₁ * r₂ ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
    refine add_le2 hWitness (add_le2 hWitness (add_le2 hWitness ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, map_mul, h2, one_mul]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    · rw [map_mul, map_mul, hb2, one_mul]
      exact hOneBound4
    · rw [map_mul]
      have : v W.b₄ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
    · nlinarith
  have hs := congrArg v hsum
  rw [map_mul, map_pow] at hs
  have hq := congrArg v hProdBound
  rw [map_mul, map_mul, map_pow, hG] at hq
  have hDPos : 0 < v (x₁ - x₂) ^ 2 := pow_pos (v.pos hδ) 2
  have hDBound2 : v (x₁ - x₂) ^ 2 ≤ max r₁ r₂ ^ 2 := pow_le_pow_left₀ (v.nonneg _) hD 2
  have hSquareBound6 : max r₁ r₂ ^ 2 < (r₁ * r₂) ^ 2 := pow_lt_pow_left₀ hrAux8 (by linarith) (by norm_num)
  by_contra hlt
  push Not at hlt
  have hp0 : 0 ≤ v monomialOf := v.nonneg _
  have hm0 : 0 ≤ v originalWittFamily := v.nonneg _
  have ht : 1 < v originalWittFamily := by
    by_contra ht
    push Not at ht
    have hEleven : v monomialOf * v originalWittFamily ≤ 1 := by nlinarith
    have : v monomialOf * v originalWittFamily * v (x₁ - x₂) ^ 2 ≤ 1 * v (x₁ - x₂) ^ 2 :=
      mul_le_mul_of_nonneg_right hEleven hDPos.le
    linarith
  rw [abs_add_eq_left_of_lt2 hWitness (show v monomialOf < v originalWittFamily by linarith)] at hs
  have h3 : v monomialOf * (v originalWittFamily * v (x₁ - x₂) ^ 2) ≤ 1 * (v originalWittFamily * v (x₁ - x₂) ^ 2) :=
    mul_le_mul_of_nonneg_right hlt (by positivity)
  have h4 : (r₁ * r₂) ^ 2 ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
  nlinarith

private lemma large_add_x_of_ne_large_x (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂) :
    1 < v ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0) := by
  obtain ⟨hb2, hProductEstimate, hLeMul, hbEightVal, -⟩ := id hN
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  change 1 < v (((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2)
  have e₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₁.1
  have e₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₂.1
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set monomialOf := ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxp
  set originalWittFamily := ((y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
    W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxm
  have hp : monomialOf * (x₁ - x₂) ^ 2 = (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  have hm : originalWittFamily * (x₁ - x₂) ^ 2 = (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
      W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  clear_value monomialOf originalWittFamily
  have hsum : (originalWittFamily + monomialOf) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆ := by
    rw [add_mul, hp, hm]
    simp only [b₂, b₄, b₆]
    linear_combination 2 * e₁ + 2 * e₂
  have hProductIdentity : (monomialOf * (x₁ - x₂) ^ 2) * (originalWittFamily * (x₁ - x₂) ^ 2) = (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ -
      W.b₆ * (x₁ + x₂) - W.b₈) * (x₁ - x₂) ^ 2 := by
    rw [hp, hm]
    linear_combination (norm := skip)
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - importedTwoCubic W x₂ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) -
        3 * (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
          (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₁ +
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - importedTwoCubic W x₁ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) +
        (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ - (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₂
    simp only [importedTwoCubic, b₂, b₄, b₆, b₈]
    ring
  have hProdBound : monomialOf * originalWittFamily * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hδ) ?_
    linear_combination hProductIdentity
  exact large_root_of_x_sum_product hWitness hN h2 hx hx₁ hx₂ hsum hProdBound

private lemma add_zero_or_large_x (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {P Q : W.toAffine.Point}
    (hP : P = 0 ∨ 1 < v (P.xRep 0)) (hQ : Q = 0 ∨ 1 < v (Q.xRep 0)) :
    P + Q = 0 ∨ 1 < v ((P + Q).xRep 0) := by
  rcases hP with rfl | hP
  · rwa [zero_add]
  rcases hQ with rfl | hQ
  · rw [add_zero]
    exact Or.inr hP
  cases P with
  | zero => simp [← Affine.Point.zero_def] at hP
  | some x₁ y₁ h₁ =>
  cases Q with
  | zero => simp [← Affine.Point.zero_def] at hQ
  | some x₂ y₂ h₂ =>
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hP hQ
  by_cases hx : x₁ = x₂
  · subst hx
    rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | hy
    · exact double_zero_or_large_x hWitness hN h2 h₁ hP
    · exact Or.inl (Affine.Point.add_of_Y_eq rfl hy)
  · exact Or.inr (large_add_x_of_ne_large_x hWitness hN h2 h₁ h₂ hx hP hQ)

private lemma nsmul_zero_or_large_x (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {R : W.toAffine.Point}
    (hR : R = 0 ∨ 1 < v (R.xRep 0)) (m : ℕ) : m • R = 0 ∨ 1 < v ((m • R).xRep 0) := by
  induction m with
  | zero => exact Or.inl (zero_nsmul R)
  | succ m ih =>
    rw [succ_nsmul]
    exact add_zero_or_large_x hWitness hN h2 ih hR

private lemma one_le_abs_two_cubic_of_torsion (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : LocalBInvariantConditions v W) (h2 : v (2 : K) = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : W.toAffine.Point} (hpQ : p • Q = 0) (hQ : Q ≠ 0) (hpos : truncatedXSize v W Q = 1) :
    1 ≤ v (importedTwoCubic W (Q.xRep 0)) := by
  have hodd : (p + 1) / 2 * 2 = p + 1 := by
    have := hp.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := this
    omega
  have hQLe3 : ((p + 1) / 2) • (Q + Q) = Q := by
    rw [← two_nsmul, smul_smul, hodd, succ_nsmul, hpQ, zero_add]
  cases Q with
  | zero => exact absurd (Affine.Point.zero_def).symm hQ
  | some x y h =>
  have hbEightVal := hN.2.2.2.1
  have hx : 1 ≤ v x := by
    by_contra hlt
    push Not at hlt
    have hsq : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hbEightVal)
    have : truncatedXSize v W (Affine.Point.some x y h) < 1 := by
      unfold truncatedXSize
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      exact max_lt (min_lt_of_left_lt hlt) hsq
    linarith
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  by_contra hψ
  push Not at hψ
  have hx1 : v x = 1 := by
    refine le_antisymm (not_lt.mp fun h' => ?_) hx
    rw [abs_two_cubic_of_large_x hWitness hN h2 h'] at hψ
    have : 1 < v x ^ 3 := one_lt_pow₀ h' (by norm_num)
    linarith
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    rw [Affine.Point.add_self_of_Y_eq hy, nsmul_zero] at hQLe3
    exact hQ hQLe3.symm
  have hD := large_double_x_of_small_two_cubic hWitness hN h2 h hy hx1 hψ
  rcases nsmul_zero_or_large_x hWitness hN h2 (Or.inr hD) ((p + 1) / 2) with h0 | h1
  · rw [hQLe3] at h0
    exact hQ h0
  · rw [hQLe3] at h1
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h1
    linarith

theorem torsion_product_bound_of_unit_sizes : TorsionProductLowerBound := by
  intro K _ v W p T hWitness hN hp hFifth hvp hT hpos
  have h2 := abs_two_eq_one_of_prime_small hWitness hp hFifth hvp
  have hΔ := abs_discriminant_eq_abs_b8 hWitness hN
  have hbEightPos : 0 < v W.b₈ := v.pos hN.2.2.2.2
  have hpT : p • T = 0 := hT ▸ addOrderOf_nsmul_eq_zero T
  have hk : ∀ k ∈ Finset.Ico 1 p, 1 ≤ v (importedTwoCubic W ((k • T).xRep 0)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine one_le_abs_two_cubic_of_torsion hWitness hN h2 hp (by omega) ?_ ?_ (hpos k)
    · rw [smul_comm, hpT, smul_zero]
    · intro h0
      have := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hT] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  unfold normalizedTorsionProduct
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  have h1 : 1 ≤ ∏ k ∈ Finset.Ico 1 p, v (importedTwoCubic W ((k • T).xRep 0)) := Finset.one_le_prod₀ hk
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hbEightPos.ne')]
  exact one_le_pow₀ h1

end ArithmeticResults
