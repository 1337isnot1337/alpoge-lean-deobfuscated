/- Reading edition
Combines critical line bounds for the trapezoid Mellin transform with log-derivative
estimates at s = 2 to bound zero sums of products of axiomatic L-functions by (x^{3/2}+4x)
times conductor and degree data.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroSumsForThreeHalvesOrderGrowth
import P.SpecialSubvarieties.D.DigammaSeriesAndGammaRLogDerivBound
import P.SpecialSubvarieties.R.RealPartLogDerivZeroExpansion
import P.SpecialSubvarieties.L.LSeriesBoundFromMangoldtMajorant
import P.SpecialSubvarieties.T.TrapezoidMellinEvaluations

namespace Deduction2
namespace Core

open Complex

theorem norm_zeroMultiplicitySum_le (F : ℂ → ℂ) (g : ℂ → ℂ) : ‖zeroMultiplicitySum F g‖ ≤ zeroMultiplicitySumReal F (fun ρ => ‖g ρ‖) := by
  unfold zeroMultiplicitySum zeroMultiplicitySumReal
  have hn : ∀ ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ =
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖ := by
    intro ρ; rw [norm_mul, Complex.norm_natCast]
  by_cases hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖)
  · calc _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hn] using hs)
      _ = _ := by simp only [hn]
  · have h2 : ¬ Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
      intro h; apply hs
      have := summable_norm_iff.mpr h
      simpa only [hn] using this
    rw [tsum_eq_zero_of_not_summable h2, norm_zero]
    exact tsum_nonneg (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

theorem inv_norm_mul_succ_le (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
  rw [norm_mul]
  have hA : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have hB : ‖ρ + 1‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, hρ]
    simp only [Complex.one_re, Complex.one_im]; ring
  have hNormRhoPos : 0 < ‖ρ‖ := by
    apply norm_pos_iff.mpr; intro h; rw [h] at hρ; norm_num at hρ
  have hB0 : 0 < ‖ρ + 1‖ := by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hρ, Complex.one_re, Complex.zero_re] at this; norm_num at this
  have hD : 0 < (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by positivity
  have hAB : (‖ρ‖ * ‖ρ + 1‖) ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
    rw [mul_pow, hA, hB]
  have key : (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by positivity
    have := mul_self_lt_mul_self h0 hcon
    nlinarith [sq_nonneg ρ.im, mul_nonneg (sq_nonneg ρ.im) (sq_nonneg ρ.im)]
  calc 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 3 / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hD]; linarith
    _ = 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by ring

theorem re_completion_sub_lSeries_le (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) (hQ : 1 ≤ Q)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) :
    (completionLogDeriv m a b Q 2 - LSeries c 2).re ≤
      Real.log Q / 2 + 3 / 2 * (m : ℝ) + 3 / 2 * ((a + b : ℕ) : ℝ) := by
  have h2 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  have h3 : ((3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 + 1 := by push_cast; ring
  have hA := re_logDeriv_gammaR_le_log2 2 0 le_rfl (by norm_num)
  have hB := re_logDeriv_gammaR_le_log2 3 0 (by norm_num) le_rfl
  rw [h2] at hA
  rw [h3] at hB
  simp only [abs_zero, zero_add] at hA hB
  have hL := norm_lSeries_le_of_mangoldt_bound c _ hc 2 (by norm_num)
  have hNegReLSeriesLe : -(LSeries c 2).re ≤ ‖LSeries c 2‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hLogTwoLt := Real.log_two_lt_d9
  have hab : ((a + b : ℕ) : ℝ) = a + b := by push_cast; ring
  have e : (completionLogDeriv m a b Q 2 - LSeries c 2).re = 3 / 2 * (m : ℝ) + Real.log Q / 2 +
      (a : ℝ) * (logDeriv Gammaℝ 2).re + (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re -
        (LSeries c 2).re := by
    unfold completionLogDeriv
    have em : (m : ℂ) * (1 / 2 + 1 / (2 - 1)) = ((3 / 2 * (m : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have eq : (Real.log Q : ℂ) / 2 = ((Real.log Q / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [em, eq, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_natCast a,
      ← Complex.ofReal_natCast b, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [e]
  have ha : (a : ℝ) * (logDeriv Gammaℝ 2).re ≤ (a : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have hb : (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re ≤ (b : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have ha' : (a : ℝ) * Real.log 2 ≤ (a : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hb' : (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [hab] at hL ⊢
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  linarith

private theorem norm_zeroSum_trapezoid_le (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : satisfiesAnalyticConditions F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ‖zeroMultiplicitySum F (trapezoidMellin x)‖ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
      zeroMultiplicitySumReal F (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) := by
  obtain ⟨hd, hg, hz, -, -, -⟩ := hF
  set K : ℝ := x ^ (3 / 2 : ℝ) + 4 * x with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set h : ℂ → ℝ := fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)
    with hh
  have h0 : ∀ ρ, 0 ≤ h ρ := fun ρ => by simp only [hh]; positivity
  have h2 : F 2 ≠ 0 := by
    intro h2; have := hz 2 h2; norm_num at this
  have hbound : ∀ ρ : ℂ, F ρ = 0 → ‖((h ρ : ℝ) : ℂ)‖ ≤ 10 * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    intro ρ hρ
    have hZRho := hz ρ hρ
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 ρ)]
    have hn : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hZRho]; ring
    have h1 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ρ]) (by norm_num)
    have hp : 0 < (1 + ‖ρ‖) ^ 2 := by positivity
    have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = 1 / (1 + ‖ρ‖) ^ 2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
    have hDenomPos : 0 < ((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2 := by positivity
    have h4 : h ρ ≤ 10 * (1 / (1 + ‖ρ‖) ^ 2) := by
      simp only [hh]
      rw [div_le_iff₀ hDenomPos, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [norm_nonneg ρ, sq_nonneg (‖ρ‖ - 1), sq_nonneg ρ.im]
    rw [h3] at h1
    nlinarith
  have hsC := summable_zero_multiplicity_mul_of_decay F hd hg 2 h2 (fun ρ => ((h ρ : ℝ) : ℂ)) 10 hbound
  have hOrderWeightSummable : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    rw [← Complex.summable_ofReal]
    refine hsC.congr (fun ρ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  have hWeightedNormLe : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖trapezoidMellin x ρ‖ ≤
      2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    intro ρ
    have hZRho := hz ρ ρ.2
    have e1 := norm_trapezoidMellin_critical_le x hx ρ hZRho
    have e2 := inv_norm_mul_succ_le ρ hZRho
    have hTwiceWeightEq : 2 * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) = 2 * h ρ := by
      simp only [hh]; norm_num
    have hNormLeWeight : ‖trapezoidMellin x ρ‖ ≤ 2 * K * h ρ := by
      calc ‖trapezoidMellin x ρ‖ ≤ K / ‖(ρ : ℂ) * (ρ + 1)‖ := e1
        _ = K * (1 / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
        _ ≤ K * (2 * h ρ) := by rw [← hTwiceWeightEq]; exact mul_le_mul_of_nonneg_left e2 hK0
        _ = 2 * K * h ρ := by ring
    have := mul_le_mul_of_nonneg_left hNormLeWeight
      (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt F (ρ : ℂ)))
    calc _ ≤ _ := this
      _ = _ := by ring
  have hsL : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖trapezoidMellin x ρ‖) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hWeightedNormLe
      (hOrderWeightSummable.mul_left (2 * K))
  calc ‖zeroMultiplicitySum F (trapezoidMellin x)‖ ≤ zeroMultiplicitySumReal F (fun ρ => ‖trapezoidMellin x ρ‖) := norm_zeroMultiplicitySum_le F _
    _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, 2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) :=
        Summable.tsum_le_tsum hWeightedNormLe hsL (hOrderWeightSummable.mul_left _)
    _ = 2 * K * zeroMultiplicitySumReal F h := by rw [tsum_mul_left]; rfl

theorem sum_norm_zeroSum_trapezoid_le {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, satisfiesAnalyticConditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : hasReflectedNormSymmetry (fun s => ∏ j ∈ S, F j s)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ j ∈ S, ‖zeroMultiplicitySum (F j) (trapezoidMellin x)‖ ≤
      (x ^ (3 / 2 : ℝ) + 4 * x) *
        (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
  have hd := sum_zeros_poisson_eq_logDeriv_real S F c m a b Q hF hsym 2 0 (by norm_num)
  have e : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  rw [e] at hd
  calc ∑ j ∈ S, ‖zeroMultiplicitySum (F j) (trapezoidMellin x)‖
      ≤ ∑ j ∈ S, 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          zeroMultiplicitySumReal (F j) (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) :=
        Finset.sum_le_sum (fun j hj =>
          norm_zeroSum_trapezoid_le (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x hx)
    _ = 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (completionLogDeriv (m j) (a j) (b j) (Q j) 2 - LSeries (c j) 2).re := by
        rw [← Finset.mul_sum, hd]
    _ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (Real.log (Q j) / 2 + 3 / 2 * (m j : ℝ) + 3 / 2 * ((a j + b j : ℕ) : ℝ)) := by
        gcongr with j hj
        obtain ⟨-, -, -, hQ, hc, -⟩ := hF j hj
        exact re_completion_sub_lSeries_le (c j) (m j) (a j) (b j) (Q j) hQ hc
    _ = (x ^ (3 / 2 : ℝ) + 4 * x) *
          (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast; ring

end Core
end Deduction2
