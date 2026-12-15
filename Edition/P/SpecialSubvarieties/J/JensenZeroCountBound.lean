/- Reading edition
Bounds the total multiplicity of zeros within distance r of s0 by log(M/‖F(s0)‖)/log 2 for
an entire function bounded by M on the circle of radius 2r.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.E.EntireFunctionZeroMultiplicities

namespace Deduction2
namespace Core
namespace ZeroCount

open Complex Filter Topology Metric

theorem sum_zero_orders_le_log_ratio (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) (r M : ℝ)
    (hr : 0 < r) (hM : 1 ≤ M) (hb : ∀ z : ℂ, ‖z - s₀‖ = 2 * r → ‖F z‖ ≤ M) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, F ρ = 0 ∧ ‖ρ - s₀‖ ≤ r) :
    ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) ≤ Real.log (M / ‖F s₀‖) / Real.log 2 := by
  have hAbsTwoR : |2 * r| = 2 * r := abs_of_pos (by linarith)
  have hr1 : |r| = r := abs_of_pos hr
  have hA : AnalyticOnNhd ℂ F (closedBall s₀ |2 * r|) := fun z _ => hF.analyticAt z
  have hA' : AnalyticOnNhd ℂ F (closedBall s₀ r) := fun z _ => hF.analyticAt z
  have key := hA.sum_divisor_le (c := s₀) (r := r) (R := 2 * r) (M := M)
    (by rw [hr1]; exact hr) (by rw [hr1, hAbsTwoR]; linarith) hM h₀
    (by
      intro z hz
      rw [hAbsTwoR, mem_sphere_iff_norm] at hz
      exact hb z hz)
  rw [show 2 * r / r = 2 by field_simp, hr1] at key
  set D := MeromorphicOn.divisor F (closedBall s₀ r) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall s₀ r)
  have hDivisorEqOrder : ∀ ρ ∈ T, D ρ = (analyticOrderNatAt F ρ : ℤ) := by
    intro ρ hρ
    have hmem : ρ ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm]; exact (hT ρ hρ).2
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA' hmem, ← natOrder_cast_eq_analyticOrderAt F hF s₀ h₀ ρ]
    simp
  have hsub : T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, hDivisorEqOrder ρ hρ]
    have := analyticOrderNat_pos_of_zero F hF s₀ h₀ ρ (hT ρ hρ).1
    omega
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA' u
  have hsum : ∑ ρ ∈ T, D ρ ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum D hfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  have hcast : ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) = ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl hDivisorEqOrder]
    push_cast
    rfl
  rw [hcast]
  calc ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum
    _ ≤ _ := key

end ZeroCount
end Core
end Deduction2
