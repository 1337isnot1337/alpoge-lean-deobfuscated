/- Reading edition
Constructs rational points on the sextic family for parameters at least thirteen and uses
a denominator estimate to bound their coordinate heights from below.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace sextic_rational_point_bounds

lemma sextic_coordinate_den_lower_bound (t : ℕ) (a : ℚ) (ht : 2 ≤ t)
    (ha : a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1))) :
    4 * ((t : ℝ) ^ 2 - 1) ≤ 64 * a.den := by
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have hD : (4 * ((t : ℚ) ^ 2 - 1)) ≠ 0 := by nlinarith
  have hD' : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h1 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
  have key : (64 : ℚ) * a.den =
      4 * ((t : ℚ) ^ 2 - 1) * (4 * (3 * t - 1) * a.num - (9 * t + 15) * a.den) := by
    rw [h1, ha]
    field_simp
    ring
  have hDenomEq2 : (64 : ℤ) * a.den =
      4 * ((t : ℤ) ^ 2 - 1) * (4 * (3 * t - 1) * a.num - (9 * t + 15) * a.den) := by
    exact_mod_cast key
  have hTwoLeT : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℤ) < a.den := by exact_mod_cast a.den_pos
  have hDz : (0 : ℤ) < 4 * ((t : ℤ) ^ 2 - 1) := by nlinarith
  set k : ℤ := 4 * (3 * t - 1) * a.num - (9 * t + 15) * a.den with hkDef2
  have hk : 1 ≤ k := by
    by_contra hk
    have hkNonpos : k ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hDz.le hkNonpos]
  have hBoundDen : 4 * ((t : ℤ) ^ 2 - 1) ≤ 64 * a.den := by
    rw [hDenomEq2]
    nlinarith
  exact_mod_cast hBoundDen

end sextic_rational_point_bounds

theorem sextic_rational_point_bounds : SexticRationalPointBounds := by
  intro t a ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  have hD : (0 : ℚ) < 4 * ((t : ℚ) ^ 2 - 1) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(3 * t ^ 2 - 10 * t - 1) * (3 * t ^ 2 + 2 * t + 3) * (t ^ 2 + 10 * t - 3) /
      (32 * (t - 1) ^ 3 * (t + 1) ^ 2), ?_, ?_⟩
    · have h1 : (0 : ℚ) < 3 * t ^ 2 - 10 * t - 1 := by nlinarith
      have h2 : (0 : ℚ) < 3 * t ^ 2 + 2 * t + 3 := by nlinarith
      have h3 : (0 : ℚ) < t ^ 2 + 10 * t - 3 := by nlinarith
      have h4 : (0 : ℚ) < t - 1 := by linarith
      have h5 : (0 : ℚ) < t + 1 := by linarith
      positivity
    · have h4 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
      have h5 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
      have hTSqNe : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
      rw [sexticFamily]
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat, map_one,
        map_natCast]
      subst ha
      generalize (t : ℚ) = x at h4 h5 hTSqNe ⊢
      have h7 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      rw [h7]
      field_simp
      ring
  · rw [ha, abs_le, le_div_iff₀ hD, div_le_iff₀ hD]
    constructor <;> nlinarith
  · have : a ≤ 7 / 8 := by
      rw [ha, div_le_iff₀ hD]
      nlinarith
    rw [abs_sub_comm]
    exact le_abs.mpr (Or.inl (by linarith))
  · have hden := sextic_rational_point_bounds.sextic_coordinate_den_lower_bound t a (by omega) ha
    have hThirteenLeT : (13 : ℝ) ≤ t := by exact_mod_cast ht
    have hM : (a.den : ℝ) ≤ mulHeight₁ a := by
      rw [Rat.mulHeight₁_eq_max]
      exact_mod_cast le_max_right _ _
    have he : (32 : ℝ) ≤ Real.exp 5 := by
      have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [h1]
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
    have hpos : (0 : ℝ) < mulHeight₁ a := mulHeight₁_pos a
    have hle : (t : ℝ) ^ 2 ≤ mulHeight₁ a * Real.exp 5 := by nlinarith
    have hLogLe := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hpos.ne' (Real.exp_pos 5).ne', Real.log_exp, Real.log_pow] at hLogLe
    rw [logHeight₁_eq_log_mulHeight₁]
    push_cast at hLogLe
    linarith

end ArithmeticCore.MilnorWood2.Algebra3
