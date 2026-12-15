/- Reading edition
Combines height transfer, growth bounds, and weighted elimination to obtain computable
height and prime selection results, and bounds the height constant by Ackermann level
fifteen.
-/

import P.Arithmetic.C.ComputableHeightBoundConsequences
import P.Arithmetic.C.ComputableGrowthBoundsAssemblyPart2
import P.Arithmetic.C.ClosedFormAckermannDiophantineBounds
import P.Vojta.C.ComputabilityOfGrowthAmplification
import P.Arithmetic.E.ExplicitBoundsAssembly

namespace ArithmeticCore.ComputableHeightEstimates
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds ArithmeticCore.EffectiveHeights

theorem deriv_le_of_monomial_bound : ComputableHeightAndCountBounds := computable_height_and_count_of_weak_bound HeightTransfer2.alg_of_size_count_of_lift HeightTransfer2.valuation_to_absolute_value_reduction V.Bounded2.ExplicitInequalities2.coordinate_bound_of_relation_polys
  computable_amplify_growth intermediate_growth_bound

theorem sharp_inequalities_and_all_degrees : AbcCriteria := prime_selection_of_inputs HeightTransfer2.alg_of_size_count_of_lift HeightTransfer2.valuation_to_absolute_value_reduction V.Bounded2.ExplicitInequalities2.coordinate_bound_of_relation_polys
  computable_amplify_growth combined_computable_growth_bound

theorem computable_height_bound2 : computableHeightBound := height_result_of_weighted_elimination WeightedCopyFamily.explicit_inequalities_hold WeightedCopyFamily.empty_set_bound_reduction_holds EffectiveDiophantineBounds2.Closed2.ack_twelve_elimination_bound

theorem height_constant_le_ack_fifteen (g : ℕ) : weakAckermannJump g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have hIterBound : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (amplify_growth_le_ack_succ_iterate (G := weakAckermannBound) (m := 13) (by norm_num) (hIterBound _ mono step) g).trans (iterate_ack_le_ack_succ 14 5 g)

end ArithmeticCore.ComputableHeightEstimates
