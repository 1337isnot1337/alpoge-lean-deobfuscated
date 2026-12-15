/- Reading edition
Constructs positivity bounds and proves that a computable Boolean function decides whether
every term of a simple integer recurrence is nonnegative.
-/

import P.Roth.S.SubspaceArithmeticCorollaries
import P.Roth.S.SimpleRecurrenceStepData
import P.Roth.P.PositivityReductionAssembly

namespace ArithmeticCore.Roth2.Subspace2

noncomputable def positivityThreshold (k H : ℕ) : ℕ := zeroIndexBound simpleStepBound cubicDegreeBound k H

noncomputable def positivityFiniteBound (k H : ℕ) : ℕ := totalZeroBound simpleStepBound cubicDegreeBound k H

private theorem cube_bound_computable2 : Computable fun q : ℕ × ℕ => cubicDegreeBound q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [cubicDegreeBound]; ring

theorem positivity_threshold_valid : PositivityThresholdWith2 positivityThreshold :=
  (positivity_bounds_of_inputs _ _ simple_step_data cube_bound_valid).1

theorem positivity_finite_bound_valid : PositivityFiniteWith2 positivityFiniteBound :=
  (positivity_bounds_of_inputs _ _ simple_step_data cube_bound_valid).2

theorem computable_positivity_bounds_exist :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith2 N ∧
      PositivityFiniteWith2 N' :=
  computable_positivity_of_inputs simple_data_computable _ cube_bound_computable2 cube_bound_valid

theorem simplePositivityDecisionProof :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList2 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence2 a init m) :=
  positivity_decision_of_inputs simple_data_computable _ cube_bound_computable2 cube_bound_valid

end ArithmeticCore.Roth2.Subspace2
