/- Reading edition
Expands the log-derivative of the real Gamma factor as a digamma-type series, dominates
each term integrably, and evaluates its vertical-line integral against a trapezoidal
Mellin weight as a sum over trivial zeros.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin
import P.SpecialSubvarieties.T.TrapezoidMellinTransformBounds
import P.SpecialSubvarieties.T.TrapezoidMellinLineIntegrals
import P.SpecialSubvarieties.T.TrivialPointMellinSumBounds
import P.SpecialSubvarieties.G.GammaRLogDerivativeFormulas

namespace Deduction2
namespace Core
namespace NormBounds

open Complex Filter Topology MeasureTheory

private lemma rpow_three_halves_eq_mul_sqrt (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def hFix5 (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def hUSpec3 (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  hFix5 r k t * trapezoidMellin x (2 + t * I)

private noncomputable def gammaSeriesMajorant (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma norm_digammaSeriesTerm_le (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖hFix5 r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have hRePos : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have hImEq : z.im = t := by simp [hz]
  have hkNonneg4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrNonneg5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hZNe : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hRePos] at this
    simp at this
    linarith
  have hKAddOne : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : hFix5 r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold hFix5
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hRePos, hImEq]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    rpow_three_halves_eq_mul_sqrt _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have hOneLeA : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have hSqEq5 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hQSq : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hQPos : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hZNe
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, hQSq, hn2, hSqEq5]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 hQPos]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ hQPos]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrable_sqrt_div_one_add_sq : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), rpow_three_halves_eq_mul_sqrt _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have hSqEq5 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [hSqEq5]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma weightedDigammaTerm_eq_sub (x : ℝ) (r k : ℕ) (t : ℝ) :
    hUSpec3 x r k t = (1 / (2 * ((k : ℂ) + 1))) * trapezoidMellin x (2 + t * I) -
      trapezoidMellin x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold hUSpec3 hFix5
  ring

private lemma re_neg_trivial_zero_lt_two (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have hkNonneg4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrNonneg5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrable_weightedDigammaTerm (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (hUSpec3 x r k) := by
  have : hUSpec3 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * trapezoidMellin x (2 + t * I) -
      trapezoidMellin x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (weightedDigammaTerm_eq_sub x r k)
  rw [this]
  exact ((integrable_trapezoidMellin_line x hx).const_mul _).sub
    (integrable_trapezoidMellin_div x hx _ (re_neg_trivial_zero_lt_two r k))

private lemma integral_weightedDigammaTerm (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, hUSpec3 x r k t = -(2 * Real.pi) * trapezoidMellin x (-(2 * (k : ℂ) + r)) := by
  have : hUSpec3 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * trapezoidMellin x (2 + t * I) -
      trapezoidMellin x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (weightedDigammaTerm_eq_sub x r k)
  rw [this, integral_sub ((integrable_trapezoidMellin_line x hx).const_mul _)
    (integrable_trapezoidMellin_div x hx _ (re_neg_trivial_zero_lt_two r k)), integral_const_mul,
    integral_trapezoidMellin_line_eq_zero x hx, integral_trapezoidMellin_div_eq x hx _ (re_neg_trivial_zero_lt_two r k)]
  ring

private lemma norm_weightedDigammaTerm_le_bound (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖hUSpec3 x r k t‖ ≤ gammaSeriesMajorant x k t := by
  unfold hUSpec3 gammaSeriesMajorant
  calc ‖hFix5 r k t * trapezoidMellin x (2 + t * I)‖ = ‖hFix5 r k t‖ * ‖trapezoidMellin x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (norm_digammaSeriesTerm_le r hr k t) (norm_trapezoidMellin_le_line_two x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma summable_inv_rpow_three_halves :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma summable_termDominatingBound (x : ℝ) (t : ℝ) : Summable (fun k => gammaSeriesMajorant x k t) := by
  unfold gammaSeriesMajorant
  exact (summable_inv_rpow_three_halves.mul_right _).mul_left _

private lemma integrable_tsum_termDominatingBound (x : ℝ) : Integrable (fun t => ∑' k, gammaSeriesMajorant x k t) := by
  have : (fun t => ∑' k, gammaSeriesMajorant x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold gammaSeriesMajorant
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrable_sqrt_div_one_add_sq.const_mul _

private lemma hasSum_weightedDigammaTerm (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => hUSpec3 x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * trapezoidMellin x (2 + t * I)) := by
  have hRePos : 0 < (2 + t * I + (r : ℂ)).re := by
    have hrNonneg5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (GammaRLogDerivBound.hasSum_logDeriv_gammaR _ hRePos).mul_right _

private lemma log_deriv_gamma_real_mul_eq_tsum_sub (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * trapezoidMellin x (2 + t * I) = ∑' k, hUSpec3 x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * trapezoidMellin x (2 + t * I) := by
  rw [(hasSum_weightedDigammaTerm x r t).tsum_eq]
  ring

private lemma integrable_tsum_weightedDigammaTerm (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, hUSpec3 x r k t) := by
  refine Integrable.mono' (integrable_tsum_termDominatingBound x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, hUSpec3 x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrable_weightedDigammaTerm x hx r k).1)
      (ae_of_all _ fun t => (hasSum_weightedDigammaTerm x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖hUSpec3 x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_weightedDigammaTerm_le_bound x hx r hr k t)
        (summable_termDominatingBound x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => norm_weightedDigammaTerm_le_bound x hx r hr k t) hs (summable_termDominatingBound x t))

theorem integrable_logDeriv_gammaR_mul_weight (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * trapezoidMellin x (2 + t * I)) := by
  simp_rw [log_deriv_gamma_real_mul_eq_tsum_sub x r]
  exact (integrable_tsum_weightedDigammaTerm x hx r hr).sub ((integrable_trapezoidMellin_line x hx).const_mul _)

theorem integral_logDeriv_gammaR_mul_weight (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * trapezoidMellin x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + r)) := by
  simp_rw [log_deriv_gamma_real_mul_eq_tsum_sub x r]
  rw [integral_sub (integrable_tsum_weightedDigammaTerm x hx r hr) ((integrable_trapezoidMellin_line x hx).const_mul _),
    integral_const_mul, integral_trapezoidMellin_line_eq_zero x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => gammaSeriesMajorant x k t)
    (fun k => (integrable_weightedDigammaTerm x hx r k).1)
    (fun k => ae_of_all _ fun t => norm_weightedDigammaTerm_le_bound x hx r hr k t)
    (ae_of_all _ fun t => summable_termDominatingBound x t) (integrable_tsum_termDominatingBound x)
    (ae_of_all _ fun t => (hasSum_weightedDigammaTerm x r t).summable.hasSum)
  simp_rw [integral_weightedDigammaTerm x hx r] at h
  exact h.unique (((summable_trapezoidMellin_trivialPoints x hx r hr).of_norm).hasSum.mul_left _)

end NormBounds
end Core
end Deduction2
