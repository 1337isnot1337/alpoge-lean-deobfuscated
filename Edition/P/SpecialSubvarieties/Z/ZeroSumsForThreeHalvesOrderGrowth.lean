/- Reading edition
For entire functions of growth order at most 3/2, proves summability of zero
multiplicities against decay of order 7/4 and expresses differences of logarithmic
derivatives as sums over zeros.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroCountGrowthBound
import P.SpecialSubvarieties.S.SummabilityFromThreeHalvesCounting
import P.SpecialSubvarieties.L.LogDerivativeZeroExpansion

namespace Deduction2
namespace Core

open Complex

theorem summable_zero_multiplicity_weighted (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : hasThreeHalvesOrderGrowth F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := ZeroCount.zero_count_le_rpow_three_halves F hF hG s₀ h₀
  refine ZeroCount.summable_of_three_halves_counting (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro ρ hρ
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    exact ⟨x.2, hT x hx⟩)
  simpa [Finset.sum_map] using h

theorem summable_zero_multiplicity_mul_of_decay (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : hasThreeHalvesOrderGrowth F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (g : ℂ → ℂ) (K : ℝ)
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
  have hs := summable_zero_multiplicity_weighted F hF hG s₀ h₀
  refine Summable.of_norm_bounded (hs.mul_left K) (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg ρ ρ.2) (Nat.cast_nonneg _)
    _ = K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by ring

theorem logDeriv_sub_eq_zero_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : hasThreeHalvesOrderGrowth F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = zeroMultiplicitySum F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  exact ZeroCount.logDeriv_sub_eq_zero_sum2 F hF hG s s₀ hs hs₀

end Core
end Deduction2
