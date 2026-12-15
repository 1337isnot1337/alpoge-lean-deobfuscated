/- Reading edition
For Re s > 1, the Dedekind zeta function times the correction factor at primes dividing N
equals the product of Dirichlet L-functions modulo N.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.C.CyclotomicMangoldtCharacterSum
import P.SpecialSubvarieties.B.BadPrimeEulerProductAnalytic
import P.SpecialSubvarieties.D.DirichletLFunctionExpLog
import P.Analytic.H.HeckeLSeriesEulerLogarithm

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dedekindZeta_mul_badEuler_eq_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * badEulerFactor N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ summable_char_mangoldt_div_log χ hs
  have hLogQuotientEq : (fun n : ℕ ↦ (ChebyshevBounds.numberFieldMangoldt K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, mangoldt_eq_sum_chars_add_bad (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (ChebyshevBounds.numberFieldMangoldt K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [hLogQuotientEq, LSeries_add (LSeriesSummable.sum hsum) (lSeriesSummable_badPrimeCoeffs hN hs0),
      LSeries_sum hsum]
  rw [ChebyshevBounds.dedekindZeta_eq_exp_series hs, badEulerProduct_eq_exp_neg_lSeries hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (LFunction_eq_exp_LSeries χ hs).symm

end PairBounds2

end Deduction2
