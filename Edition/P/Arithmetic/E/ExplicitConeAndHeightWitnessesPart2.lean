/- Reading edition
Constructs explicit cone, depth and height bounds from relation estimates and quantitative
inputs, then establishes the corresponding height inequality and computable existence
result.
-/

import P.Arithmetic.Q.QuantitativeInputsFromIteratedLifts
import P.Arithmetic.C.ComputableHeightBoundConstruction
import P.AbelianHeights.E.ExplicitComputableBoundFunctionsPart2

namespace ArithmeticCore.Effective.EffectiveHeightBounds3

open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.CyclotomicSpecialization ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

def coneGrowthBound (t : ℕ) : ℕ := 2 * finalGrowth (cumulativeTowerBudget vanishingOrderSlopeBound) t

theorem cone_estimates_of_relation_growth : existsBoundedThetaCone coneGrowthBound levelBoundGrowth := by
  intro g hg
  obtain ⟨h₀, h⟩ := (bound_inequalities_and_computable QuantitativeInputAssembly.box_estimates_of_three_lifts Size2.effective_noether_normalization).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : unipotentRelationsBound g M ≤ coneGrowthBound (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, is_bounded_mono3 le hs, hS⟩

def explicitDepthIndex : ℕ → ℕ → ℕ := depthIndex levelBoundGrowth

def explicitHeightError : ℕ → ℕ → ℕ → ℕ → ℕ := heightErrorBound coneGrowthBound sixfoldJumpGrowth (jump2 (jump2 sixfoldJumpGrowth))

theorem explicit_height_bound : thetaHeightBoundWith explicitDepthIndex explicitHeightError :=
  have l := (QuantitativeInputAssembly.jump_iterate_property.2.2.2.2 _ fun _ => le_rfl).2.1
  height_bound_of_cone_estimates l.2.2.2.2.1 l.2.2.1 (QuantitativeInputAssembly.dual_core_package QuantitativeInputAssembly.jump_iterate_property.2.1 _ fun _ => le_rfl) cone_estimates_of_relation_growth

theorem exists_computable_height_bounds : computableThetaHeightBound :=
  computable_height_bounds_of_inputs (main_bound_computable_holds QuantitativeInputAssembly.box_estimates_of_three_lifts Size2.effective_noether_normalization)

end ArithmeticCore.Effective.EffectiveHeightBounds3
