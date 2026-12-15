/- Reading edition
Shows the series of χ(n)Λ(n)/log n is summable for Re s > 1 and that the Dirichlet
L-function equals the exponential of this series there.
-/

import Mathlib
import P.Analytic.L.LSeriesExponentialLogDerivative

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem summable_char_mangoldt_div_log {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  have hLogNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hMangoldtNonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hMangoldtNonneg,
    Real.norm_of_nonneg hLogNonneg]
  calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n
      ≤ 1 * Real.log n / Real.log n := by
        gcongr
        exact χ.norm_le_one n
    _ ≤ 1 := by rw [one_mul]; exact div_self_le_one _

theorem LFunction_eq_exp_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s =
      exp (LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, DirichletCharacter.LSeries_eq_exp_LSeries χ hs]

end PairBounds2

end Deduction2
