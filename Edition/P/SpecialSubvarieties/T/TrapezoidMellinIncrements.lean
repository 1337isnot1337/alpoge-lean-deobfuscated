/- Reading edition
Computes the exact increment of the trapezoid Mellin transform at exponent 1 between x and
y, and bounds its increment at exponent 0 by (y−x)(log y + 1).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidMellinEvaluations

namespace Deduction2
namespace ExplicitEstimates

open Complex

theorem trapezoidMellin_one_sub_eq (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    Core.trapezoidMellin y 1 - Core.trapezoidMellin x 1 = (((y - x) * (x + y - 3) / 2 : ℝ) : ℂ) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.trapezoidMellin_one_eq y hy, Core.trapezoidMellin_one_eq x hx, ← Complex.ofReal_sub]
  congr 1
  ring

theorem trapezoidMellin_zero_sub_le (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖Core.trapezoidMellin y 0 - Core.trapezoidMellin x 0‖ ≤ (y - x) * (Real.log y + 1) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.trapezoidMellin_zero_eq y hy, Core.trapezoidMellin_zero_eq x hx, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  rw [Real.log_div hx0.ne' hy0.ne'] at h2
  have hMulLogSubLeSub : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = y - x := by field_simp
  have h2' : y * (Real.log x - Real.log y) ≤ x - y := by
    calc y * (Real.log x - Real.log y) ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h2 hy0.le
      _ = x - y := by field_simp
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  have m1 : 0 ≤ (y - x) * Real.log 2 := mul_nonneg hd hLogTwoNonneg
  have hSubMulLogNonneg : 0 ≤ (y - x) * (Real.log x + 1 - 2 * Real.log 2) := mul_nonneg hd (by linarith)
  rw [abs_of_nonneg]
  · nlinarith
  · nlinarith

end ExplicitEstimates
end Deduction2
