/- Reading edition
Evaluates the Mellin transform of a trapezoid weight in closed form and at s = 0 and 1.
Also bounds it on the critical line and summed over trivial zeros at negative even and odd
integers.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin
import P.SpecialSubvarieties.T.TrapezoidMellinSpecialValues
import P.SpecialSubvarieties.T.TrapezoidMellinTransformBounds
import P.SpecialSubvarieties.T.TrivialPointMellinSumBounds

namespace Deduction2
namespace Core

open Complex

theorem trapezoidWeight_natCast_eq_sub (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : trapezoidWeight x n = x - n := by
  exact NormBounds.trapezoidWeight_natCast_eq x n hn hnx

theorem trapezoidMellin_eq_closed_form2 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    trapezoidMellin x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact NormBounds.trapezoidMellin_eq_closed_form x hx s h₀ h₁

theorem trapezoidMellin_one_eq (x : ℝ) (hx : 2 ≤ x) : trapezoidMellin x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact NormBounds.trapezoidMellin_one x hx

theorem trapezoidMellin_zero_eq (x : ℝ) (hx : 2 ≤ x) :
    trapezoidMellin x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact NormBounds.trapezoidMellin_zero x hx

theorem norm_trapezoidMellin_critical_le (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖trapezoidMellin x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact NormBounds.norm_trapezoidMellin_le_critical_line x hx ρ hρ

theorem norm_tsum_even_trivial_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact NormBounds.norm_tsum_even_trivialPoints_le x hx

theorem norm_tsum_odd_trivial_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact NormBounds.norm_tsum_odd_trivialPoints_le x hx

end Core
end Deduction2
