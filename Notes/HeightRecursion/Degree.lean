import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Bounding the degree together with the log root discriminant -/

open NumberField Module

namespace HeightRecursion

variable (F : Type) [Field F] [NumberField F]

theorem log_discr_nonneg : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

-- Project 06 · P.M77537 · lines 6–43 · adapted
/-- One factor of 9/4 cancels the prefactor in the discriminant estimate. -/
theorem discr_lower (hd : 1 < finrank ℚ F) :
    (2 : ℝ) ^ (finrank ℚ F - 1) ≤ |(discr F : ℝ)| := by
  calc
    _ ≤ (9 / 4 : ℝ) ^ (finrank ℚ F - 1) := by gcongr; norm_num
    _ = (4 / 9 : ℝ) * (9 / 4) ^ finrank ℚ F := by
      conv_rhs => rw [← Nat.sub_add_cancel hd.le, pow_succ]
      ring
    _ ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ finrank ℚ F := by
      gcongr
      linarith [Real.pi_gt_three]
    _ ≤ _ := by simpa only [Int.cast_abs] using abs_discr_ge hd

/-- In degree at least two the two terms use at most 3L/2 and L/2 beyond 1. -/
theorem degree_sum :
    let d : ℝ := finrank ℚ F
    let L := Real.log |(discr F : ℝ)|
    d + L / d ≤ 1 + 2 * L := by
  intro d L
  have hL : 0 ≤ L := log_discr_nonneg F
  by_cases hd : 1 < finrank ℚ F
  · have hd' : 2 ≤ d := by unfold d; exact_mod_cast (show 2 ≤ finrank ℚ F from hd)
    have h := Real.log_le_log (by positivity) (discr_lower F hd)
    rw [Real.log_pow, Nat.cast_sub hd.le, Nat.cast_one] at h
    have hlog : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdeg : (d - 1) * (2 / 3) ≤ L :=
      (mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ d - 1)).trans h
    have hdiv : L / d ≤ L / 2 := div_le_div_of_nonneg_left hL (by norm_num) hd'
    linarith
  · have hpos : 0 < finrank ℚ F := finrank_pos
    have hd' : d = 1 := by unfold d; exact_mod_cast (show finrank ℚ F = 1 by omega)
    rw [hd', div_one]
    linarith

end HeightRecursion
