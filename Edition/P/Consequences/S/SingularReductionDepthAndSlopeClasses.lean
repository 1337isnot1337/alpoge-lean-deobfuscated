/- Reading edition
Classifies points with singular reduction by depth and tangent slope, bounding their
labels by the discriminant exponent and showing that equally labeled points have
nonsingular difference.
-/

module
public import P.Consequences.S.ShortCurveNonsingularReductionCriteria

public section

noncomputable section

namespace ArithmeticResults

open WeierstrassCurve
open scoped WithZero

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {A B : K}

private lemma mul_mul_lt_sq_of_bounds {a b c w : ℤᵐ⁰} (ha : a ≤ w) (hb : b ≤ w) (hc : c < 1) (hw : 0 < w) :
    a * b * c < w ^ 2 :=
  calc a * b * c ≤ w * w * c := mul_le_mul_of_nonneg_right (mul_le_mul' ha hb) zero_le
    _ < w * w * 1 := mul_lt_mul_of_pos_left hc (mul_pos hw hw)
    _ = w ^ 2 := by rw [mul_one, sq]

private lemma neg_discriminant_factor_expansion {x y : K} (h : y ^ 2 = x ^ 3 + A * x + B) :
    -(4 * A ^ 3 + 27 * B ^ 2) = (3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
      (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) := by
  have hB : B = y ^ 2 - x ^ 3 - A * x := by linear_combination -h
  subst hB
  ring

private def HasSingularReductionCoords (v : Valuation K ℤᵐ⁰) (A B x y : K) : Prop :=
  y ^ 2 = x ^ 3 + A * x + B ∧ v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

private def depth (v : Valuation K ℤᵐ⁰) (A x y : K) : ℤᵐ⁰ := max (v (3 * x ^ 2 + A)) (v y)

private lemma valuation_four_eighteen_twentySeven (h2 : v 2 = 1) (h3 : v 3 = 1) : v 4 = 1 ∧ v 18 = 1 ∧ v 27 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  · rw [show (18 : K) = 2 * 3 * 3 by norm_num, map_mul, map_mul, h2, h3, one_mul, one_mul]
  · rw [show (27 : K) = 3 * 3 * 3 by norm_num, map_mul, map_mul, h3, one_mul, one_mul]

private lemma valuation_x_eq_one_of_singular (h3 : v 3 = 1) (hA : v A = 1) {x y : K} (hs : HasSingularReductionCoords v A B x y) :
    v x = 1 := by
  obtain ⟨-, hx, -, hb⟩ := hs
  refine le_antisymm hx (not_lt.1 fun hlt => ?_)
  have h1 : v (3 * x ^ 2) < v A := by
    rw [map_mul, map_pow, h3, one_mul, hA]
    exact pow_lt_one₀ zero_le hlt two_ne_zero
  rw [Valuation.map_add_eq_of_lt_right v h1, hA] at hb
  exact lt_irrefl _ hb

private lemma valuation_linear_term_lt_one (h3 : v 3 = 1) {x y : K} (hs : HasSingularReductionCoords v A B x y) :
    v (2 * A * x + 3 * B) < 1 := by
  obtain ⟨he, hx, hy, hb⟩ := hs
  have e : 2 * A * x + 3 * B = 3 * y ^ 2 - x * (3 * x ^ 2 + A) := by linear_combination -3 * he
  rw [e]
  refine Valuation.map_sub_lt v ?_ ?_
  · rw [map_mul, map_pow, h3, one_mul]
    exact pow_lt_one₀ zero_le hy two_ne_zero
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt hb

private lemma valuation_sub_x_lt_one_of_singular (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : HasSingularReductionCoords v A B x₁ y₁) (hs₂ : HasSingularReductionCoords v A B x₂ y₂) : v (x₁ - x₂) < 1 := by
  have e : 2 * A * (x₁ - x₂) = (2 * A * x₁ + 3 * B) - (2 * A * x₂ + 3 * B) := by ring
  have h := Valuation.map_sub_lt v (valuation_linear_term_lt_one h3 hs₁) (valuation_linear_term_lt_one h3 hs₂)
  rwa [← e, map_mul, map_mul, h2, hA, one_mul, one_mul] at h

private lemma depth_bounds_and_strict_criterion (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : HasSingularReductionCoords v A B x y) :
    0 < depth v A x y ∧ depth v A x y < 1 ∧ v (4 * A ^ 3 + 27 * B ^ 2) ≤ depth v A x y ^ 2 ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ↔
        v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) < depth v A x y ^ 2) := by
  have hx1 := valuation_x_eq_one_of_singular h3 hA hs
  obtain ⟨he, -, hy, hb⟩ := hs
  set w := depth v A x y with hw
  have hbw : v (3 * x ^ 2 + A) ≤ w := le_max_left _ _
  have hyw : v y ≤ w := le_max_right _ _
  have hw1 : w < 1 := max_lt hb hy
  obtain ⟨h4, hEighteenVal, hTwentySevenVal⟩ := valuation_four_eighteen_twentySeven (v := v) h2 h3
  have hQ : v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2)) =
      v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) := by
    rw [map_mul, map_pow, map_mul, h3, hx1, one_mul, one_pow, one_mul]
  have hQuarticLe : v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) ≤ w ^ 2 := by
    refine Valuation.map_sub_le v ?_ ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hbw 2
    · rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
      exact pow_le_pow_left₀ zero_le hyw 2
  have hR : ∀ g : ℤᵐ⁰, w ^ 3 ≤ g →
      v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) ≤ g := by
    intro g hgMem
    refine Valuation.map_sub_le v (Valuation.map_sub_le v ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, hEighteenVal, h3, hx1, one_mul, one_mul, one_mul]
      refine le_trans ?_ hgMem
      rw [pow_succ' w 2]
      exact mul_le_mul' hbw (pow_le_pow_left₀ zero_le hyw 2)
    · rw [map_mul, map_pow, h4, one_mul]
      exact (pow_le_pow_left₀ zero_le hbw 3).trans hgMem
    · rw [map_mul, map_pow, hTwentySevenVal, one_mul]
      exact (pow_le_pow_left₀ zero_le hyw 4).trans
        ((pow_le_pow_of_le_one zero_le hw1.le (by norm_num)).trans hgMem)
  have hDiscrEq : v (4 * A ^ 3 + 27 * B ^ 2) =
      v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
        (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)) := by
    rw [← neg_discriminant_factor_expansion he, Valuation.map_neg]
  have hDiscrLe : v (4 * A ^ 3 + 27 * B ^ 2) ≤ w ^ 2 := by
    rw [hDiscrEq]
    exact Valuation.map_add_le v (hQ ▸ hQuarticLe)
      (hR _ (pow_le_pow_of_le_one zero_le hw1.le (by norm_num)))
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne zero_le fun h0 => hD (le_antisymm ?_ zero_le)
    rwa [← h0, zero_pow two_ne_zero] at hDiscrLe
  have hQuarticTermVal : v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)
      < w ^ 2 := (hR _ le_rfl).trans_lt (pow_lt_pow_right_of_lt_one₀ hw0 hw1 (by norm_num))
  refine ⟨hw0, hw1, hDiscrLe, ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rw [← hQ, eq_sub_of_add_eq (neg_discriminant_factor_expansion he).symm]
    exact Valuation.map_sub_lt v (by rwa [Valuation.map_neg]) hQuarticTermVal
  · rw [hDiscrEq]
    exact Valuation.map_add_lt v (hQ ▸ hlt) hQuarticTermVal

private lemma tangent_properties_of_strict_depth (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : HasSingularReductionCoords v A B x y)
    (hlt : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2) :
    v (3 * x ^ 2 + A) = depth v A x y ∧ v y = depth v A x y ∧
      v ((3 * x ^ 2 + A) / (2 * y)) = 1 ∧ v (((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 3 * x) < 1 ∧
      y ≠ 0 := by
  obtain ⟨hw0, -, -, hiff⟩ := depth_bounds_and_strict_criterion h2 h3 hA hD hs
  have hE := hiff.1 hlt
  have hx1 := valuation_x_eq_one_of_singular h3 hA hs
  set w := depth v A x y with hw
  have h4 := (valuation_four_eighteen_twentySeven (v := v) h2 h3).1
  have hValEq64 : v (4 * (3 * x) * y ^ 2) = v y ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
  have hSqVal : v ((3 * x ^ 2 + A) ^ 2) = v (3 * x ^ 2 + A) ^ 2 := map_pow _ _ _
  have heq : v (3 * x ^ 2 + A) = v y := by
    rcases lt_trichotomy (v (3 * x ^ 2 + A)) (v y) with h | h | h
    · exfalso
      have hwy : w = v y := max_eq_right h.le
      have hl : v ((3 * x ^ 2 + A) ^ 2) < v (4 * (3 * x) * y ^ 2) := by
        rw [hSqVal, hValEq64]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_right v hl, hValEq64, hwy] at hE
      exact lt_irrefl _ hE
    · exact h
    · exfalso
      have hwb : w = v (3 * x ^ 2 + A) := max_eq_left h.le
      have hl : v (4 * (3 * x) * y ^ 2) < v ((3 * x ^ 2 + A) ^ 2) := by
        rw [hSqVal, hValEq64]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_left v hl, hSqVal, hwb] at hE
      exact lt_irrefl _ hE
  have hbw : v (3 * x ^ 2 + A) = w := by rw [hw, depth, heq, max_self]
  have hyw : v y = w := heq ▸ hbw
  have hy0 : y ≠ 0 := fun h => hw0.ne (by rw [← hyw, h, map_zero])
  refine ⟨hbw, hyw, ?_, ?_, hy0⟩
  · rw [map_div₀, map_mul, h2, one_mul, hbw, hyw, div_self hw0.ne']
  · have hTwoNeZero : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have e : ((3 * x ^ 2 + A) / (2 * y)) ^     2 - 3 * x =
        ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x)     * y ^ 2) / (2 * y) ^ 2 := by
      field_simp
      ring
    rw [e, map_div₀, map_pow, map_mul, h2,     one_mul, hyw]
    exact (div_lt_one₀ (pow_pos hw0 2)).2 hE

private lemma slope_derivative_factorizations [DecidableEq K] {x₁ y₁ x₂ y₂ : K}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂)) {ℓ : K}
    (hℓ : ℓ = (shortWeierstrassCurve2 A B).toAffine.slope x₁ x₂ y₁ y₂) :
    3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - (ℓ ^ 2 - x₁ - x₂)) ∧
      3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - (ℓ ^ 2 - x₁ - x₂)) := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ -y₂ := fun h => hxy ⟨rfl, h⟩
    have hValEq64 : y₁ = y₂ := by
      have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.1 hm with h | h
      · linear_combination h
      · exact absurd (by linear_combination h) hy
    subst hValEq64
    have hy0 : y₁ ≠ 0 := fun h => hy (by rw [h, neg_zero])
    have hneg : (shortWeierstrassCurve2 A B).toAffine.negY x₁ y₁ = -y₁ := by
      simp [Affine.negY, shortWeierstrassCurve2]
    have hTwoNeZero : (2 : K) ≠ 0 := fun h => hy (by linear_combination y₁ * h)
    have hSlopeEq : ℓ = (3 * x₁ ^ 2 + A) / (2 * y₁) := by
      rw [hℓ, Affine.slope_of_Y_ne rfl (by rw [hneg]; exact hy), hneg]
      congr 1
      · simp [shortWeierstrassCurve2]
      · ring
    subst hSlopeEq
    constructor <;>
    · rw [sub_self, zero_mul]
      field_simp
      ring
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [Affine.slope_of_X_ne hx] at hℓ
    subst hℓ
    constructor
    · field_simp
      linear_combination h₂ - h₁
    · field_simp
      linear_combination (x₁ - x₂) * (h₂ - h₁)

private lemma singular_triple_contradiction (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : K}
    (hs₁ : HasSingularReductionCoords v A B x₁ y₁) (hs₂ : HasSingularReductionCoords v A B x₂ y₂) (hs₃ : HasSingularReductionCoords v A B x₃ y₃)
    (hx₃ : x₁ + x₂ + x₃ = ℓ ^ 2)
    (hl₁ : 3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - x₃))
    (hl₂ : 3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - x₃))
    (hw : depth v A x₂ y₂ = depth v A x₁ y₁)
    (hDepthCase : v (4 * A ^ 3 + 27 * B ^ 2) = depth v A x₁ y₁ ^ 2 ∨
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
        v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1)) : False := by
  obtain ⟨hw0, -, -, hiff⟩ := depth_bounds_and_strict_criterion h2 h3 hA hD hs₁
  have hx1 := valuation_x_eq_one_of_singular h3 hA hs₁
  have h12 := valuation_sub_x_lt_one_of_singular h2 h3 hA hs₁ hs₂
  have h13 := valuation_sub_x_lt_one_of_singular h2 h3 hA hs₁ hs₃
  have h23 := valuation_sub_x_lt_one_of_singular h2 h3 hA hs₂ hs₃
  have hDerivTwoLeDepth : v (3 * x₂ ^ 2 + A) ≤ depth v A x₁ y₁ := hw ▸ le_max_left _ _
  have hYTwoLeDepth : v y₂ ≤ depth v A x₁ y₁ := hw ▸ le_max_right _ _
  set w := depth v A x₁ y₁ with hwDef
  have hDerivOneLeW : v (3 * x₁ ^ 2 + A) ≤ w := le_max_left _ _
  have hYOneLeW : v y₁ ≤ w := le_max_right _ _
  have hl : v ℓ ≤ 1 := by
    have hValLe39 : v (ℓ ^ 2) ≤ 1 := by
      rw [← hx₃]
      exact Valuation.map_add_le v (Valuation.map_add_le v hs₁.2.1 hs₂.2.1) hs₃.2.1
    rw [map_pow] at hValLe39
    exact not_lt.1 fun h => not_lt.2 hValLe39 (one_lt_pow₀ h two_ne_zero)
  have hd : v (x₁ - x₂) ≤ w := by
    have hTwoXOne : v (2 * x₁) = 1 := by rw [map_mul, h2, hx1, one_mul]
    have hsum : v (x₁ + x₂) = 1 := by
      have e : x₁ + x₂ = 2 * x₁ - (x₁ - x₂) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left v (hTwoXOne ▸ h12), hTwoXOne]
    have e : (3 * x₁ ^ 2 + A) - (3 * x₂ ^ 2 + A) = 3 * (x₁ - x₂) * (x₁ + x₂) := by ring
    have hle := Valuation.map_sub_le v hDerivOneLeW hDerivTwoLeDepth
    rwa [e, map_mul, map_mul, h3, hsum, one_mul, mul_one] at hle
  have hd' : v (x₂ - x₁) ≤ w := by rwa [Valuation.map_sub_swap]
  have h4 := (valuation_four_eighteen_twentySeven (v := v) h2 h3).1
  rcases hDepthCase with hDepthEq | ⟨hlt, hLt34⟩
  · refine (hiff.2 ?_).ne hDepthEq
    have e : (3 * x₁ ^ 2 + A) ^ 2 - 4 * (3 * x₁) * y₁ ^ 2 =
        (4 * ℓ * y₁) * (x₁ - x₂) * (x₁ - x₃) + (x₁ - x₂) * (x₁ - x₂) * (x₁ - x₃) ^ 2 -
          y₁ * y₁ * (4 * ((x₁ - x₂) + (x₁ - x₃))) := by
      linear_combination (3 * x₁ ^ 2 + A + 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃)) * hl₁ -
        4 * y₁ ^ 2 * hx₃
    rw [e]
    refine Valuation.map_sub_lt v (Valuation.map_add_lt v ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine mul_mul_lt_sq_of_bounds ?_ hd h13 hw0
      rw [map_mul, map_mul, h4, one_mul]
      exact (mul_le_of_le_one_left' hl).trans hYOneLeW
    · rw [map_mul, map_mul, map_pow]
      exact mul_mul_lt_sq_of_bounds hd hd (pow_lt_one₀ zero_le h13 two_ne_zero) hw0
    · rw [map_mul, map_mul]
      refine mul_mul_lt_sq_of_bounds hYOneLeW hYOneLeW ?_ hw0
      rw [map_mul, h4, one_mul]
      exact Valuation.map_add_lt v h12 h13
  · obtain ⟨hb1, hy1, -, -, hTangentFirst⟩ := tangent_properties_of_strict_depth h2 h3 hA hD hs₁ hlt
    obtain ⟨-, hy2, -, -, hTangentSecond⟩ := tangent_properties_of_strict_depth h2 h3 hA hD hs₂ (hw ▸ hlt)
    rw [hw] at hy2
    have hTwoNeZero : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have hMulLt : ∀ {a b : K}, v a ≤ w → v b < 1 → v (a * b) < w := fun {a b} ha hb => by
      rw [map_mul]
      calc v a * v b ≤ w * v b := mul_le_mul_of_nonneg_right ha zero_le
        _ < w * 1 := mul_lt_mul_of_pos_left hb hw0
        _ = w := mul_one w
    have hq₁ : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) < 1 := by
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ = ((x₁ - x₂) * (x₁ - x₃)) / (2 * y₁) := by
        rw [← hl₁]
        field_simp
      rw [e, map_div₀, show v (2 * y₁) = w by rw [map_mul, h2, one_mul, hy1]]
      exact (div_lt_one₀ hw0).2 (hMulLt hd h13)
    have hq₂ : v ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) < 1 := by
      have e : (3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ = ((x₂ - x₁) * (x₂ - x₃)) / (2 * y₂) := by
        rw [← hl₂]
        field_simp
      rw [e, map_div₀, show v (2 * y₂) = w by rw [map_mul, h2, one_mul, hy2]]
      exact (div_lt_one₀ hw0).2 (hMulLt hd' h23)
    have hValLe39 : v (2 * ℓ) < 1 := by
      have e : 2 * ℓ = ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) -
          ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) - ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) := by ring
      rw [e]
      exact Valuation.map_sub_lt v (Valuation.map_sub_lt v hLt34 hq₁) hq₂
    rw [map_mul, h2, one_mul] at hValLe39
    have e : 3 * x₁ ^ 2 + A = 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃) := by linear_combination hl₁
    have hlt' : v (3 * x₁ ^ 2 + A) < w := by
      rw [e]
      refine Valuation.map_add_lt v ?_ (hMulLt hd h13)
      rw [map_mul, map_mul, h2, one_mul, hy1]
      calc v ℓ * w < 1 * w := mul_lt_mul_of_pos_right hValLe39 hw0
        _ = w := one_mul w
    exact hlt'.ne hb1

private lemma tangent_slopes_congruent_up_to_sign (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : HasSingularReductionCoords v A B x₁ y₁) (hs₂ : HasSingularReductionCoords v A B x₂ y₂)
    (hValBound6 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2)
    (hValBoundTwo : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 ∨
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  obtain ⟨-, -, hu₁, hq₁, -⟩ := tangent_properties_of_strict_depth h2 h3 hA hD hs₁ hValBound6
  obtain ⟨-, -, hu₂, hq₂, -⟩ := tangent_properties_of_strict_depth h2 h3 hA hD hs₂ hValBoundTwo
  set s₁ := (3 * x₁ ^ 2 + A) / (2 * y₁)
  set s₂ := (3 * x₂ ^ 2 + A) / (2 * y₂)
  have hx := valuation_sub_x_lt_one_of_singular h2 h3 hA hs₁ hs₂
  have hDiffSumLt : v ((s₁ - s₂) * (s₁ + s₂)) < 1 := by
    have e : (s₁ - s₂) * (s₁ + s₂) = (s₁ ^ 2 - 3 * x₁) - (s₂ ^ 2 - 3 * x₂) + 3 * (x₁ - x₂) := by
      ring
    rw [e]
    refine Valuation.map_add_lt v (Valuation.map_sub_lt v hq₁ hq₂) ?_
    rwa [map_mul, h3, one_mul]
  by_cases h : v (s₁ - s₂) < 1
  · exact Or.inl h
  · right
    rw [map_mul] at hDiffSumLt
    exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le (not_lt.1 h)) hDiffSumLt

private def IsStrictDepthTangentSlope (v : Valuation K ℤᵐ⁰) (A B r : K) : Prop :=
  ∃ x y : K, HasSingularReductionCoords v A B x y ∧ v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ∧
    r = (3 * x ^ 2 + A) / (2 * y)

private lemma slopes_congruent_of_same_branch (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ r : K}
    (hs₁ : HasSingularReductionCoords v A B x₁ y₁) (hs₂ : HasSingularReductionCoords v A B x₂ y₂)
    (hValBound6 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2)
    (hValBoundTwo : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2)
    (hr : IsStrictDepthTangentSlope v A B r)
    (hiff : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  by_cases h : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1
  · simpa using Valuation.map_sub_lt v h (hiff.1 h)
  · obtain ⟨x, y, hs, hlt, rfl⟩ := hr
    have h' := mt hiff.2 h
    have a₁ := (tangent_slopes_congruent_up_to_sign h2 h3 hA hD hs₁ hs hValBound6 hlt).resolve_left h
    have a₂ := (tangent_slopes_congruent_up_to_sign h2 h3 hA hD hs₂ hs hValBoundTwo hlt).resolve_left h'
    have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) =
        ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x ^ 2 + A) / (2 * y)) -
          ((3 * x₂ ^ 2 + A) / (2 * y₂) + (3 * x ^ 2 + A) / (2 * y)) := by ring
    rw [e]
    exact Valuation.map_sub_lt v a₁ a₂

private lemma log_depth_bounds_and_criterion (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDiscVal : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {x y : K}
    (hs : HasSingularReductionCoords v A B x y) :
    WithZero.exp (WithZero.log (depth v A x y)) = depth v A x y ∧
      WithZero.log (depth v A x y) < 0 ∧ -(n : ℤ) ≤ 2 * WithZero.log (depth v A x y) ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ↔
        -(n : ℤ) < 2 * WithZero.log (depth v A x y)) := by
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDiscVal]; exact WithZero.exp_ne_zero
  obtain ⟨hw0, hw1, hle, -⟩ := depth_bounds_and_strict_criterion h2 h3 hA hD hs
  set w := depth v A x y
  have he : WithZero.exp (WithZero.log w) = w := WithZero.exp_log hw0.ne'
  have hsq : w ^ 2 = WithZero.exp (2 * WithZero.log w) := by
    rw [two_mul, WithZero.exp_add, he, sq]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hw1
    exact hw1
  · rwa [hDiscVal, hsq, WithZero.exp_le_exp] at hle
  · rw [hDiscVal, hsq, WithZero.exp_lt_exp]

open Classical in
private def depthBranchLabel (v : Valuation K ℤᵐ⁰) (A B : K) (r x y : K) : ℕ :=
  2 * (-WithZero.log (depth v A x y)).toNat - if v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ∧
    v ((3 * x ^ 2 + A) / (2 * y) - r) < 1 then 1 else 0

private lemma depth_branch_label_bounds (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDiscVal : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x y : K}
    (hs : HasSingularReductionCoords v A B x y) : 0 < depthBranchLabel v A B r x y ∧ depthBranchLabel v A B r x y ≤ n := by
  obtain ⟨-, hL, hle, hlt⟩ := log_depth_bounds_and_criterion h2 h3 hA hDiscVal hs
  have hi : ((-WithZero.log (depth v A x y)).toNat : ℤ) = -WithZero.log (depth v A x y) :=
    Int.toNat_of_nonneg (by omega)
  unfold depthBranchLabel
  split_ifs with h
  · have := hlt.1 h.1
    omega
  · omega

private lemma depth_and_branch_of_label_eq (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDiscVal : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x₁ y₁ x₂ y₂ : K}
    (hs₁ : HasSingularReductionCoords v A B x₁ y₁) (hs₂ : HasSingularReductionCoords v A B x₂ y₂)
    (h : depthBranchLabel v A B r x₁ y₁ = depthBranchLabel v A B r x₂ y₂) :
    depth v A x₂ y₂ = depth v A x₁ y₁ ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) = depth v A x₁ y₁ ^ 2 ∨
        (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
          v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2 ∧
          (v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔
            v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1))) := by
  obtain ⟨e₁, hL₁, -, -⟩ := log_depth_bounds_and_criterion h2 h3 hA hDiscVal hs₁
  obtain ⟨e₂, hL₂, -, -⟩ := log_depth_bounds_and_criterion h2 h3 hA hDiscVal hs₂
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDiscVal]; exact WithZero.exp_ne_zero
  have hle₁ := (depth_bounds_and_strict_criterion h2 h3 hA hD hs₁).2.2.1
  set L₁ := WithZero.log (depth v A x₁ y₁)
  set L₂ := WithZero.log (depth v A x₂ y₂)
  have hi₁ : ((-L₁).toNat : ℤ) = -L₁ := Int.toNat_of_nonneg (by omega)
  have hi₂ : ((-L₂).toNat : ℤ) = -L₂ := Int.toNat_of_nonneg (by omega)
  unfold depthBranchLabel at h
  have hc : L₁ = L₂ ∧ ((v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1) ↔ (v (4 * A ^ 3 + 27 * B ^ 2) <
        depth v A x₂ y₂ ^ 2 ∧ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1)) := by
    split_ifs at h with c₁ c₂ c₂
    · exact ⟨by omega, iff_of_true c₁ c₂⟩
    · omega
    · omega
    · exact ⟨by omega, iff_of_false c₁ c₂⟩
  have hw : depth v A x₂ y₂ = depth v A x₁ y₁ := by rw [← e₁, ← e₂, hc.1]
  refine ⟨hw, or_iff_not_imp_left.2 fun hE => ?_⟩
  have d₁ := lt_of_le_of_ne hle₁ hE
  have d₂ : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2 := hw ▸ d₁
  exact ⟨d₁, d₂, fun c => (hc.2.1 ⟨d₁, c⟩).2, fun c => (hc.2.2 ⟨d₂, c⟩).2⟩

private lemma short_equation_of_nonsingular {x y : K} (h : (shortWeierstrassCurve2 A B).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have he := h.1
  rw [Affine.equation_iff] at he
  simpa [shortWeierstrassCurve2] using he

open Classical in
private def reductionClassLabel [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K) (r : K) :
    (shortWeierstrassCurve2 A B).toAffine.Point → ℕ
  | .zero => 0
  | .some x y _ => if v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1 then depthBranchLabel v A B r x y else 0

private lemma reduction_label_zero_iff_and_bound [DecidableEq K] (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    {n : ℕ} (hDiscVal : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) (r : K)
    (P : (shortWeierstrassCurve2 A B).toAffine.Point) :
    (reductionClassLabel v A B r P = 0 ↔ ¬ HasSingularReduction2 v P) ∧ reductionClassLabel v A B r P ≤ n := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨iff_of_true rfl id, Nat.zero_le n⟩
  · by_cases hP : v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1
    · have hc := depth_branch_label_bounds h2 h3 hA hDiscVal (r := r) ⟨short_equation_of_nonsingular h, hP⟩
      simp only [reductionClassLabel, ite_eq_left hP]
      exact ⟨iff_of_false hc.1.ne' (not_not.2 hP), hc.2⟩
    · simp only [reductionClassLabel, ite_eq_right hP]
      exact ⟨iff_of_true trivial hP, Nat.zero_le n⟩

private lemma nonsingular_sub_of_reduction_label_eq [DecidableEq K]
    (hsub : ∀ P Q : (shortWeierstrassCurve2 A B).toAffine.Point, ¬ HasSingularReduction2 v P →
      ¬ HasSingularReduction2 v Q → ¬ HasSingularReduction2 v (P - Q))
    (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (hDiscVal : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r : K}
    (hr : ∀ x y : K, HasSingularReductionCoords v A B x y → v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 →
      IsStrictDepthTangentSlope v A B r)
    (P Q : (shortWeierstrassCurve2 A B).toAffine.Point)
    (hPQ : reductionClassLabel v A B r P = reductionClassLabel v A B r Q) : ¬ HasSingularReduction2 v (P - Q) := by
  have hLabelP := reduction_label_zero_iff_and_bound h2 h3 hA hDiscVal r P
  have sQ := reduction_label_zero_iff_and_bound h2 h3 hA hDiscVal r Q
  by_cases hP : HasSingularReduction2 v P
  swap
  · exact hsub P Q hP (sQ.1.1 (hPQ ▸ hLabelP.1.2 hP))
  have hQ : HasSingularReduction2 v Q := not_not.1 fun hQ => hLabelP.1.1 (hPQ.trans (sQ.1.2 hQ)) hP
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [hDiscVal]; exact WithZero.exp_ne_zero
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact hP.elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact hQ.elim
  have hs₁ : HasSingularReductionCoords v A B x₁ y₁ := ⟨short_equation_of_nonsingular h₁, hP⟩
  have hs₂ : HasSingularReductionCoords v A B x₂ y₂ := ⟨short_equation_of_nonsingular h₂, hQ⟩
  have hLabelEq : depthBranchLabel v A B r x₁ y₁ = depthBranchLabel v A B r x₂ y₂ := by
    simp only [reductionClassLabel] at hPQ
    rwa [ite_eq_left hs₁.2, ite_eq_left hs₂.2] at hPQ
  obtain ⟨hw, hDepthCase⟩ := depth_and_branch_of_label_eq h2 h3 hA hDiscVal hs₁ hs₂ hLabelEq
  have hneg : (shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂ = -y₂ := by
    simp [Affine.negY, shortWeierstrassCurve2]
  rw [sub_eq_add_neg, Affine.Point.neg_some]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve2 A B).toAffine.negY x₂
      ((shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂)
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact id
  have e₃ := short_equation_of_nonsingular
    (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂) hxy)
  rw [Affine.Point.add_some hxy]
  intro h3s
  rw [Affine.negY_negY] at hxy
  have hxy' : ¬(x₁ = x₂ ∧ y₁ = -(shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂) := by
    rwa [hneg, neg_neg]
  set ℓ := (shortWeierstrassCurve2 A B).toAffine.slope x₁ x₂ y₁ ((shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂)
    with hℓ
  have hX : (shortWeierstrassCurve2 A B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [shortWeierstrassCurve2]
  have hAddXBound : v ((shortWeierstrassCurve2 A B).toAffine.addX x₁ x₂ ℓ) ≤ 1 ∧
      v ((shortWeierstrassCurve2 A B).toAffine.addY x₁ x₂ y₁ ℓ) < 1 ∧
      v (3 * (shortWeierstrassCurve2 A B).toAffine.addX x₁ x₂ ℓ ^ 2 + A) < 1 := h3s
  rw [hX] at hAddXBound e₃
  have e₂' : (shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := by
    rw [hneg, neg_sq]
    exact hs₂.1
  obtain ⟨hl₁, hl₂⟩ := slope_derivative_factorizations hs₁.1 e₂' hxy' hℓ
  have hNegCoords : HasSingularReductionCoords v A B x₂ ((shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂) := by
    rw [hneg]
    exact ⟨by rw [neg_sq]; exact hs₂.1, hQ.1, by rw [Valuation.map_neg]; exact hQ.2.1, hQ.2.2⟩
  refine singular_triple_contradiction h2 h3 hA hD hs₁ hNegCoords ⟨e₃, hAddXBound⟩ (by ring) hl₁ hl₂ ?_ ?_
  · rw [hneg, ← hw]
    simp only [depth, Valuation.map_neg]
  · rcases hDepthCase with h | ⟨hValBound6, hValBoundTwo, hiff⟩
    · exact Or.inl h
    · refine Or.inr ⟨hValBound6, ?_⟩
      have hSlopesCongruent := slopes_congruent_of_same_branch h2 h3 hA hD hs₁ hs₂ hValBound6 hValBoundTwo (hr x₁ y₁ hs₁ hValBound6) hiff
      rw [hneg]
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * -y₂) =
          (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) := by
        rw [mul_neg, div_neg, ← sub_eq_add_neg]
      rwa [e]

theorem reduction_bound_of_sub_closed : ShortFactorialOfSubClosure := by
  intro hsub K _ _ v A B h2 h3 hA hB n hDiscVal P
  have hSubResult := hsub K v A B h2 h3 hA.le hB
  obtain ⟨r, hr⟩ : ∃ r : K, ∀ x y : K, HasSingularReductionCoords v A B x y →
      v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 → IsStrictDepthTangentSlope v A B r := by
    by_cases h : ∃ r, IsStrictDepthTangentSlope v A B r
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ _ _ _ => hr⟩
    · exact ⟨0, fun x y hs hlt => absurd ⟨_, x, y, hs, hlt, rfl⟩ h⟩
  have h0 : ¬ HasSingularReduction2 v (0 : (shortWeierstrassCurve2 A B).toAffine.Point) := id
  have hNotBadPoint : ∀ R : (shortWeierstrassCurve2 A B).toAffine.Point, ¬ HasSingularReduction2 v R →
      ∀ c : ℕ, ¬ HasSingularReduction2 v (c • R) := by
    intro R hR c
    induction c with
    | zero => rw [zero_smul]; exact h0
    | succ c ih =>
      rw [succ_nsmul, ← sub_neg_eq_add]
      exact hSubResult _ _ ih (by rw [← zero_sub]; exact hSubResult _ _ h0 hR)
  have main : ∀ a b : ℕ, a < b → b < n + 2 →
      reductionClassLabel v A B r (a • P) = reductionClassLabel v A B r (b • P) →
      ¬ HasSingularReduction2 v ((n + 2).factorial • P) := by
    intro a b hab hb he
    have hm := nonsingular_sub_of_reduction_label_eq hSubResult h2 h3 hA hDiscVal hr (b • P) (a • P) he.symm
    have e : b • P - a • P = (b - a) • P := by
      rw [show b • P = (b - a) • P + a • P by rw [← add_nsmul, Nat.sub_add_cancel hab.le],
        add_sub_cancel_right]
    rw [e] at hm
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (show b - a ≤ n + 2 by omega)
    rw [hc, mul_comm, mul_smul]
    exact hNotBadPoint _ hm c
  obtain ⟨j, hj, k, hk, hMapEq, hjk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 2)) (t := Finset.range (n + 1)) (by simp)
    (f := fun m : ℕ => reductionClassLabel v A B r (m • P))
    (fun m _ => Finset.mem_range.2 (Nat.lt_succ_of_le (reduction_label_zero_iff_and_bound h2 h3 hA hDiscVal r _).2))
  simp only [Finset.mem_range] at hj hk
  rcases lt_or_gt_of_ne hMapEq with h | h
  · exact main j k h hk hjk
  · exact main k j h hj hjk.symm

end ArithmeticResults
