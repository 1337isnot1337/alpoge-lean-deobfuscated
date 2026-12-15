/- Reading edition
Proves that every coordinate weight of the constructed tuple system is at most one
whenever the parameter k is positive, using a lower bound on an imported constant.
-/

import P.Arithmetic.C.ConicVertexCoordinatesAndCongruencesPart2

open scoped NNReal
namespace ArithmeticCore.E.PositivelyHomogeneous
open ArithmeticCore.ConstantTuple2

theorem tuple_weights_at_most_one : RuleSystemBaseWeightBound := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ importedConstantSizeC k := by
    unfold importedConstantSizeC
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, roundedWeight x m ≤ 1 := fun m => by
    unfold roundedWeight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show baseWeight3 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ArithmeticCore.E.PositivelyHomogeneous
