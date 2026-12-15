/- Reading edition
Verifies the general position axioms over algebraically closed fields, covering existence,
inverses, uniqueness up to valuation, additivity, scaling and level sets of the
represented divisors.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem generic_point_base_change_proof : GenericPointBaseChangeStep := by
  intro K _ _ V
  refine ⟨fun D => budget7.exists_generalPosition D V, fun D u h => ⟨budget7.ne_zero_of_realizes h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [budget7.generalPosition_iff_valuation_eq] at *
  · rw [budget7.budget_neg, map_inv₀, h]
  · rw [h]
  · rw [budget7.divisorValue_add, budget7.budget_sub, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [budget7.budget_nsmul, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => budget7.pow_left_injective2 hn.ne' h⟩
  · rw [budget7.budget_closure_eq_sup hs]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
