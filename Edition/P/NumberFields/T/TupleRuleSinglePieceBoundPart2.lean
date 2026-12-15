/- Reading edition
Shows that every rule in the tuple construction has at most one piece by bounding the
length of its mapped list.
-/

import P.NumberFields.A.ArithmeticTupleCompatibilityStatementsPart3

namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open ConstantTuple2

theorem unit_rules_have_at_most_one_placement : UnitRulesHaveAtMostOnePlacement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end ArithmeticCore.NumberFields.PrimeSelectionBound
