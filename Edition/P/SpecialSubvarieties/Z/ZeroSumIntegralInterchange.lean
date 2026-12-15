/- Reading edition
For entire functions of order at most 3/2 with zeros on Re s = 1/2, proves summability of
multiplicities against 1/(1+γ²) and interchanges the zero sum with an integral over α.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroSumsForThreeHalvesOrderGrowth
import P.SpecialSubvarieties.E.EntireFunctionZeroMultiplicities

namespace Deduction2
namespace ExplicitEstimates

open Complex

theorem summable_zero_multiplicity_inv_one_add_sq (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.hasThreeHalvesOrderGrowth F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by
  have h0 : F 0 ≠ 0 := by
    intro h
    have := hz 0 h
    norm_num at this
  have hs := (Core.summable_zero_multiplicity_weighted F hF hG 0 h0).mul_left 5
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
  · positivity
  · have hRhoRe : (ρ : ℂ).re = 1 / 2 := hz _ ρ.2
    set n : ℝ := ‖(ρ : ℂ)‖ with hn
    set g : ℝ := (ρ : ℂ).im with hg
    have hNormNonneg : 0 ≤ n := norm_nonneg _
    have h1 : n ^ 2 = 1 / 4 + g ^ 2 := by
      rw [hn, Complex.sq_norm, Complex.normSq_apply, hRhoRe, hg]
      ring
    have h2 : 1 / (1 + g ^ 2) ≤ 5 / (1 + n) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 - n), sq_nonneg g]
    have h3 : ((1 + n) ^ 2)⁻¹ ≤ (1 + n) ^ (-(7 / 4 : ℝ)) := by
      have h4 : (1 + n) ^ (-(2 : ℝ)) ≤ (1 + n) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rwa [Real.rpow_neg (by linarith), Real.rpow_two] at h4
    have hOrderNonneg10 : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := by positivity
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + g ^ 2))
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (5 * (1 + n) ^ (-(7 / 4 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hOrderNonneg10
          calc 1 / (1 + g ^ 2) ≤ 5 / (1 + n) ^ 2 := h2
            _ = 5 * ((1 + n) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ 5 * (1 + n) ^ (-(7 / 4 : ℝ)) := by gcongr
      _ = 5 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + n) ^ (-(7 / 4 : ℝ))) := by ring

theorem zeroMultiplicitySum_integral_comm (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.hasThreeHalvesOrderGrowth F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (Y : ℝ) (hY : 1 ≤ Y) :
    Core.zeroMultiplicitySumReal F (fun ρ => ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + ρ.im ^ 2)) =
      ∫ α in (1 : ℝ)..Y, Core.zeroMultiplicitySumReal F (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)) := by
  have h0 : F 0 ≠ 0 := by
    intro h
    have := hz 0 h
    norm_num at this
  have : Countable {ρ : ℂ // F ρ = 0} := (Core.ZeroCount.zeros_countable2 F hF 0 h0).to_subtype
  have hsum := summable_zero_multiplicity_inv_one_add_sq F hF hG hz
  have hle : ∀ (ρ : {ρ : ℂ // F ρ = 0}) (t : ℝ), 1 ≤ t →
      ‖(analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2))‖ ≤
        (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)) := by
    intro ρ t ht
    have hOrderNonneg10 : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hOrderNonneg10
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hmem : ∀ t ∈ Set.uIoc (1 : ℝ) Y, 1 ≤ t := by
    intro t ht
    rw [Set.uIoc_of_le hY] at ht
    exact ht.1.le
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (1 : ℝ)) (b := Y)
    (F := fun (ρ : {ρ : ℂ // F ρ = 0}) (t : ℝ) =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2)))
    (f := fun t => Core.zeroMultiplicitySumReal F (fun ρ => 1 / (t ^ 2 + ρ.im ^ 2)))
    (fun ρ _ => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)))
    (fun ρ => by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (fun ρ => Filter.Eventually.of_forall (fun t ht => hle ρ t (hmem t ht)))
    (Filter.Eventually.of_forall (fun t _ => hsum))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht => by
      have hs : Summable (fun (ρ : {ρ : ℂ // F ρ = 0}) =>
          (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2))) :=
        Summable.of_norm_bounded hsum (fun ρ => hle ρ t (hmem t ht))
      exact hs.hasSum))
  rw [← key.tsum_eq]
  unfold Core.zeroMultiplicitySumReal
  congr 1
  funext ρ
  rw [intervalIntegral.integral_const_mul]

end ExplicitEstimates
end Deduction2
