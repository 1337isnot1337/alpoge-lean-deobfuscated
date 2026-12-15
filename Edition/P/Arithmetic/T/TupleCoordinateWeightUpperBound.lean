/- Reading edition
Proves that every coordinate weight of the rule system constructed from a finite parameter
tuple is at most one for positive k.
-/

import P.Arithmetic.C.CoordinateVanishingEstimateStatements

open scoped NNReal
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open ArithmeticCore.E

variable [Size2]

theorem tuple_weights_at_most_one : TupleWeightsAtMostOne := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega
  have hM : ∀ m : ι, coordinateWeight5 x m ≤ 1 := fun m => by
    unfold coordinateWeight5
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show baseWeight3 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
