/- Reading edition
For a finite family of functions meeting the analytic conditions with reflection-symmetric
product, expresses the multiplicity-weighted Poisson kernel sum over zeros as the real
part of completed minus Dirichlet logarithmic derivatives.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroSumsForThreeHalvesOrderGrowth
import P.SpecialSubvarieties.H.HadamardRealPartLogDerivative
import P.SpecialSubvarieties.C.CriticalLineLogDerivative
import P.SpecialSubvarieties.T.ThreeHalvesOrderGrowthProducts
import P.SpecialSubvarieties.Z.ZeroMultiplicitySumOfProducts
import P.SpecialSubvarieties.L.LSeriesBoundFromMangoldtMajorant

namespace Deduction2
namespace Core
namespace LocalZeroCount

open Complex Filter Topology Metric

theorem sum_zeros_poisson_eq_logDeriv_real {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, satisfiesAnalyticConditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : hasReflectedNormSymmetry (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, zeroMultiplicitySumReal (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (completionLogDeriv (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  classical
  set P : ℂ → ℂ := fun z => ∏ j ∈ S, F j z with hPEq
  have hd : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => (hF j hj).1
  have hG : ∀ j ∈ S, hasThreeHalvesOrderGrowth (F j) := fun j hj => (hF j hj).2.1
  have hz : ∀ j ∈ S, ∀ w : ℂ, F j w = 0 → w.re = 1 / 2 := fun j hj => (hF j hj).2.2.1
  have hLogDerivEq : ∀ j ∈ S, ∀ w : ℂ, 1 < w.re →
      logDeriv (F j) w = completionLogDeriv (m j) (a j) (b j) (Q j) w - LSeries (c j) w :=
    fun j hj => (hF j hj).2.2.2.2.2
  have hPDiff : Differentiable ℂ P := by
    intro w
    exact DifferentiableAt.fun_finsetProd (fun j hj => hd j hj w)
  have hPG : hasThreeHalvesOrderGrowth P := hasThreeHalvesOrderGrowth_prod S F hG
  have hPz : ∀ w : ℂ, P w = 0 → w.re = 1 / 2 := by
    intro w hw
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp hw
    exact hz j hj w h
  have hPNeOffLine : ∀ w : ℂ, w.re ≠ 1 / 2 → P w ≠ 0 := fun w hw h => hw (hPz w h)
  obtain ⟨κ, hκ⟩ := re_logDeriv_eq_const_add_zero_sum P hPDiff hPG hPz
  have hP2 : P 2 ≠ 0 := hPNeOffLine 2 (by norm_num)
  have hZeroOrdinatesCountable : {τ : ℝ | P ((1 / 2 : ℂ) + (τ : ℂ) * I) = 0}.Countable := by
    have hinj : Function.Injective (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * I) := by
      intro x y hxy
      have := congrArg Complex.im hxy
      simpa using this
    exact (ZeroCount.zeros_countable2 P hPDiff 2 hP2).preimage hinj
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, P ((1 / 2 : ℂ) + (t₁ : ℂ) * I) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply Cardinal.not_countable_real
    refine hZeroOrdinatesCountable.mono ?_
    intro τ _
    exact hcon τ
  have hKappaZero : κ = 0 := by
    have h1 := hκ _ ht₁
    rw [logDeriv_re_eq_zero_on_critical_line P hPDiff hsym t₁ ht₁] at h1
    have h2 : zeroMultiplicitySumReal P (fun ρ => (((1 / 2 : ℂ) + (t₁ : ℂ) * I).re - 1 / 2) /
        ‖((1 / 2 : ℂ) + (t₁ : ℂ) * I) - ρ‖ ^ 2) = 0 := by
      unfold zeroMultiplicitySumReal
      simp
    linarith
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with hZEq14
  have hZRe : z.re = σ := by simp [hZEq14]
  have hFNeZero : ∀ j ∈ S, F j z ≠ 0 := fun j hj h => by
    have := hz j hj z h
    rw [hZRe] at this
    linarith
  have hPNeZero2 : P z ≠ 0 := hPNeOffLine z (by rw [hZRe]; linarith)
  have hKappaAtZ := hκ z hPNeZero2
  rw [hKappaZero, zero_add] at hKappaAtZ
  have hLogDerivProd : logDeriv P z = ∑ j ∈ S, logDeriv (F j) z :=
    logDeriv_fun_prod hFNeZero (fun j hj => hd j hj z)
  have hZeroSumEq : ∀ j ∈ S,
      zeroMultiplicitySumReal (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
        zeroMultiplicitySumReal (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) := by
    intro j hj
    unfold zeroMultiplicitySumReal
    refine tsum_congr (fun ρ => ?_)
    have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
    have hn : ‖z - (ρ : ℂ)‖ ^ 2 = (σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hZRe, hρ]
      have hZIm : z.im = t := by simp [hZEq14]
      rw [hZIm]
      ring
    show _ * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2)) =
      _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
    rw [hn, hZRe]
  have hsum : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) ρ) := by
    intro j hj
    have hδ : 0 < σ - 1 / 2 := by linarith
    set A : ℝ := (1 + ‖z‖) / (σ - 1 / 2) + 1 with hA
    have hAPos : 0 < A := by positivity
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      ((summable_zero_multiplicity_weighted (F j) (hd j hj) (hG j hj) z (hFNeZero j hj)).mul_left ((σ - 1 / 2) * A ^ 2))
    · show 0 ≤ _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
      rw [hZRe]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le (by positivity))
    · have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
      have hDistLower : σ - 1 / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (z - (ρ : ℂ))
        rw [Complex.sub_re, hZRe, hρ, abs_of_pos hδ] at h1
        exact h1
      have hNormRhoLe : ‖(ρ : ℂ)‖ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := by
        have : (ρ : ℂ) = z - (z - (ρ : ℂ)) := by ring
        calc ‖(ρ : ℂ)‖ = ‖z - (z - (ρ : ℂ))‖ := by rw [← this]
          _ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := norm_sub_le _ _
      have hnz : 0 ≤ ‖(ρ : ℂ)‖ := norm_nonneg _
      have hx1 : 1 ≤ 1 + ‖(ρ : ℂ)‖ := by linarith
      have hx0 : 0 < 1 + ‖(ρ : ℂ)‖ := by linarith
      have hRhoNormLe2 : 1 + ‖(ρ : ℂ)‖ ≤ A * ‖z - (ρ : ℂ)‖ := by
        have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) / (σ - 1 / 2) * ‖z - (ρ : ℂ)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left hDistLower (by positivity)
        rw [hA, add_mul, one_mul]
        linarith
      have hrp : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
        rwa [Real.rpow_neg hx0.le, Real.rpow_two] at this
      have hD0 : 0 < ‖z - (ρ : ℂ)‖ := lt_of_lt_of_le hδ hDistLower
      have hg : (z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2 ≤
          (σ - 1 / 2) * A ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
        rw [hZRe, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (1 + ‖(ρ : ℂ)‖) ^ 2 ≤ (A * ‖z - (ρ : ℂ)‖) ^ 2 := pow_le_pow_left₀ hx0.le hRhoNormLe2 2
        have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
        have h4 : (σ - 1 / 2) * (A * ‖z - (ρ : ℂ)‖) ^ 2 =
            (σ - 1 / 2) * A ^ 2 * ‖z - (ρ : ℂ)‖ ^ 2 := by ring
        linarith
      have hN : (0 : ℝ) ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
      have hK0 : 0 ≤ (σ - 1 / 2) * A ^ 2 := by positivity
      show (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2) ≤
        (σ - 1 / 2) * A ^ 2 *
          ((analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)))
      calc _ ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) *
            ((σ - 1 / 2) * A ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hrp hK0)) hN
        _ = _ := by ring
  calc ∑ j ∈ S, zeroMultiplicitySumReal (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2))
      = ∑ j ∈ S, zeroMultiplicitySumReal (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        Finset.sum_congr rfl hZeroSumEq
    _ = zeroMultiplicitySumReal P (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        by
          have hProdZeroSum := zeroMultiplicitySumReal_prod S F hd z hFNeZero (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) hsum
          rw [← hPEq] at hProdZeroSum
          exact hProdZeroSum.symm
    _ = (logDeriv P z).re := hKappaAtZ.symm
    _ = (∑ j ∈ S, logDeriv (F j) z).re := by rw [hLogDerivProd]
    _ = ∑ j ∈ S, (logDeriv (F j) z).re := Complex.re_sum _ _
    _ = ∑ j ∈ S, (completionLogDeriv (m j) (a j) (b j) (Q j) z - LSeries (c j) z).re :=
        Finset.sum_congr rfl (fun j hj => by rw [hLogDerivEq j hj z (by rw [hZRe]; exact hσ)])

end LocalZeroCount
end Core
end Deduction2
