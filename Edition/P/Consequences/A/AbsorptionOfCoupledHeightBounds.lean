/- Reading edition
Combines coupled height inequalities by absorbing a fractional height contribution and
derives an explicit bound linear in the boundary and discriminant terms.
-/

module
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightEstimates

private lemma scaled_height_terms_le {m R d x z t : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hx : 0 ≤ x + 2 * d) (hz : z ≤ m * (R + 1) * (x + 2 * d))
    (ht : t ≤ 2 * (m + 1) * d) :
    1 / (8 * (m + 1) ^ 3 * (R + 1) + 1) * (5 * m * z + t + m ^ 2 * d) ≤ (x + 2 * d) / 8 + d := by
  have hpos : 0 < 8 * (m + 1) ^ 3 * (R + 1) + 1 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  have h5 : 5 * m * z ≤ 5 * m * (m * (R + 1) * (x + 2 * d)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have h6 : 5 * m ^ 2 ≤ (m + 1) ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have h7 : 0 ≤ (x + 2 * d) * (R + 1) * ((m + 1) ^ 3 - 5 * m ^ 2) :=
    mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)
  have hAuxBound : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 * (R + 1) := by
    have : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (m + 1) ^ 3) hR]
  have hGrowth := mul_le_mul_of_nonneg_right hAuxBound hd
  have hAux2 : 0 ≤ (x + 2 * d) / 8 := by positivity
  nlinarith

private lemma height_error_coefficient_le {m R C d D : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hD : 1 ≤ D) :
    m * (R + 1) * (2 * C * D + 10 * (m + 1) ^ 3 * d) ≤
      4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) * D := by
  have hCubeLe : 2 * m ≤ 4 * (m + 1) ^ 3 := by nlinarith [sq_nonneg (m + 1)]
  have hsq : 10 * m ≤ 4 * (R + m + 2) ^ 2 := by nlinarith
  have hProductNonneg9 : 0 ≤ (R + 1) * C * D := by positivity
  have e1 : 2 * m * ((R + 1) * C * D) ≤ 4 * (m + 1) ^ 3 * ((R + 1) * C * D) :=
    mul_le_mul_of_nonneg_right hCubeLe hProductNonneg9
  have hMBound2 : 0 ≤ (m + 1) ^ 3 * (R + 1) := by positivity
  have hDLeMul : d ≤ (d + 1) * D := by nlinarith
  have e2 : 10 * m * d ≤ 4 * (R + m + 2) ^ 2 * ((d + 1) * D) := by
    have := mul_le_mul hsq hDLeMul hd (by positivity)
    linarith
  have e3 := mul_le_mul_of_nonneg_left e2 hMBound2
  nlinarith

theorem height_le_of_coupled_bounds2 {m R C d : ℕ} (hm : 1 ≤ m) {hf Z₁ hθ hz D B : ℝ} (hD : 1 ≤ D) (hhf : 0 ≤ hf)
    (hB : 0 ≤ B) (h1 : hz ≤ Z₁) (h2 : Z₁ ≤ m * (R + 1) * (hf + 2 * d)) (h3 : hθ ≤ 2 * (m + 1) * d)
    (h4 : hf ≤ 1 / (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) * (5 * m * Z₁ + hθ + m ^ 2 * d) +
      C * D + 2 * (m + 1) ^ 2 * (d + hθ) + B) :
    hz ≤ ((4 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) * B +
      ((4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) : ℕ) : ℝ) * D := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcast : (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) =
      8 * ((m : ℝ) + 1) ^ 3 * ((R : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hcast] at h4
  have hx : 0 ≤ hf + 2 * d := by positivity
  have hRatioBound := scaled_height_terms_le hm₁ hR hd hx h2 h3
  have hThetaBound11 :
      2 * ((m : ℝ) + 1) ^ 2 * (d + hθ) ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) := by
    gcongr
  have hf_le : hf + 2 * d ≤ 2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B := by
    have hCD : 0 ≤ (C : ℝ) * D := by positivity
    have e1 : 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) ≤ 5 * ((m : ℝ) + 1) ^ 3 * d := by
      have : 2 * ((m : ℝ) + 1) ^ 2 * (1 + 2 * (m + 1)) ≤ 5 * ((m : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      nlinarith [mul_le_mul_of_nonneg_right this hd]
    have e2 : (4 : ℝ) * d ≤ ((m : ℝ) + 1) ^ 3 * d := by
      have : (4 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hd
    have hP : 0 ≤ ((m : ℝ) + 1) ^ 3 * d := by positivity
    linear_combination (8 / 7 : ℝ) * h4 + (8 / 7 : ℝ) * hRatioBound + (8 / 7 : ℝ) * hThetaBound11 + (8 / 7 : ℝ) * e1 +
      (6 / 7 : ℝ) * e2 + (6 / 7 : ℝ) * hCD + (6 / 7 : ℝ) * hB + (24 / 7 : ℝ) * hP
  have height_le_total : hz ≤ m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d) +
      2 * m * (R + 1) * B := by
    have : (m : ℝ) * (R + 1) * (hf + 2 * d) ≤
        m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B) :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    linarith
  have hMainBound := height_error_coefficient_le hm₁ hR hC hd hD
  have hCubeLe : 2 * (m : ℝ) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have hRRestrict : 0 ≤ ((R : ℝ) + 1) * B := by positivity
  have hBUpper := mul_le_mul_of_nonneg_right hCubeLe hRRestrict
  push_cast
  linear_combination height_le_total + hMainBound + hBUpper

end ArithmeticResults.LogCotangent2.LocalHeightEstimates
