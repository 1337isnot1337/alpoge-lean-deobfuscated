/- Reading edition
Proves that every coordinate weight of the rule system associated with a discrete
parameter tuple is at most one.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations

open scoped NNReal
namespace ArithBounds.DiscreteRules

variable [DiscreteGridParameters]

theorem tuple_system_weight_bound : tupleSystemWeightBound := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ DiscreteGridParameters.sz k := by have := DiscreteGridParameters.cubic_le_sz k; omega
  have hM : ∀ m : ι, tupleCoordWeight x m ≤ 1 := fun m => by
    unfold tupleCoordWeight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show primeDefectWeight x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ArithBounds.DiscreteRules
