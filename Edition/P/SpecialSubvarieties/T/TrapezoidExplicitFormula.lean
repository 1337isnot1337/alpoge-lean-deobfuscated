/- Reading edition
Proves an explicit formula expressing the weighted sum of coefficients times (x − n)
through trapezoid Mellin transforms at the pole, the trivial zeros and a
multiplicity-weighted sum over zeros.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroSumsForThreeHalvesOrderGrowth
import P.SpecialSubvarieties.T.TrapezoidMellinLineIntegrals
import P.SpecialSubvarieties.P.PerronFormulaForTrapezoidWeight
import P.SpecialSubvarieties.G.GammaLogDerivMellinIntegral
import P.SpecialSubvarieties.E.ExplicitFormulaTrapezoidIntegral

namespace Deduction2
namespace Core

open Complex MeasureTheory

theorem explicit_formula_weighted_sum (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : satisfiesAnalyticConditions F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (trapezoidMellin x 1 + trapezoidMellin x 0) - (a : ℂ) * ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + 1)) - zeroMultiplicitySum F (trapezoidMellin x) := by
  obtain ⟨hd, hgr, hz, -, hc, hFLast⟩ := hF
  have hG : hasThreeHalvesOrderGrowth F := hgr
  have hRe : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have hLSeries : ∀ t : ℝ, LSeries c (2 + t * I) =
      completionLogDeriv m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [hFLast _ (by rw [hRe t]; norm_num)]
    ring
  let f0 : ℝ → ℂ := fun t => trapezoidMellin x (2 + t * I)
  let g0 : ℝ → ℂ := fun t => trapezoidMellin x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => trapezoidMellin x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * trapezoidMellin x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * trapezoidMellin x (2 + t * I)
  let logDerivProd : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * trapezoidMellin x (2 + t * I)
  have hg0Int : Integrable g0 := NormBounds.integrable_trapezoidMellin_div x hx 0 (by norm_num)
  have hg1Int : Integrable g1 := NormBounds.integrable_trapezoidMellin_div x hx 1 (by norm_num)
  have hfInt : Integrable f0 := NormBounds.integrable_trapezoidMellin_line x hx
  have hh0Int : Integrable h0 := NormBounds.integrable_logDeriv_gammaR_mul_weight x hx 0 (by norm_num)
  have hh1Int : Integrable h1 := NormBounds.integrable_logDeriv_gammaR_mul_weight x hx 1 le_rfl
  have hLogInt : Integrable logDerivProd := NormBounds.integrable_logDeriv_mul_trapezoidMellin F hd hG hz x hx
  have v1 : ∫ t, g0 t = 2 * Real.pi * trapezoidMellin x 0 := NormBounds.integral_trapezoidMellin_div_eq x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * trapezoidMellin x 1 := NormBounds.integral_trapezoidMellin_div_eq x hx 1 (by norm_num)
  have v3 : ∫ t, f0 t = 0 := NormBounds.integral_trapezoidMellin_line_eq_zero x hx
  have hh0Integral : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    NormBounds.integral_logDeriv_gammaR_mul_weight x hx 0 (by norm_num)
  have hh1Integral : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    NormBounds.integral_logDeriv_gammaR_mul_weight x hx 1 le_rfl
  have v6 : ∫ t, logDerivProd t = 2 * Real.pi * zeroMultiplicitySum F (trapezoidMellin x) :=
    NormBounds.integral_logDeriv_mul_trapezoidMellin_eq F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * trapezoidMellin x (2 + t * I) =
      (m : ℂ) * g0 t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * f0 t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - logDerivProd t := by
    intro t
    simp only [f0, g0, g1, h0, h1, logDerivProd]
    rw [hLSeries t]
    unfold completionLogDeriv
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := NormBounds.integral_lseries_mul_trapezoidMellin_eq_sum c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have hMg0Int : Integrable (fun t => (m : ℂ) * g0 t) := hg0Int.const_mul _
  have hMg1Int : Integrable (fun t => (m : ℂ) * g1 t) := hg1Int.const_mul _
  have hLogQInt : Integrable (fun t => ((Real.log Q : ℂ) / 2) * f0 t) := hfInt.const_mul _
  have hAh0Int : Integrable (fun t => (a : ℂ) * h0 t) := hh0Int.const_mul _
  have hBh1Int : Integrable (fun t => (b : ℂ) * h1 t) := hh1Int.const_mul _
  have hIntPair : Integrable (fun t => (m : ℂ) * g0 t + (m : ℂ) * g1 t) := hMg0Int.add hMg1Int
  have hSumInt2 : Integrable (fun t => (m : ℂ) * g0 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * f0 t) := hIntPair.add hLogQInt
  have hIntLinearComb : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := hAh0Int.add hBh1Int
  have hSumInt : Integrable (fun t => (m : ℂ) * g0 t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * f0 t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := hSumInt2.add hIntLinearComb
  rw [integral_sub hSumInt hLogInt, integral_add hSumInt2 hIntLinearComb, integral_add hIntPair hLogQInt, integral_add hMg0Int hMg1Int,
    integral_add hAh0Int hBh1Int, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, hh0Integral, hh1Integral, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end Deduction2
