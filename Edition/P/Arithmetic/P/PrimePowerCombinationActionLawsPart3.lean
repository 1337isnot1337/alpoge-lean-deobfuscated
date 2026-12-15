/- Reading edition
Derives two action properties for prime power combinations at selected primes from the
combination laws included in the Frobenius data.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart3

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.CombinationActionLaws
open ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem combination_action_laws : CombinationActionLaws := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.scheme_tensor_admissible P hP).hEquivariant E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.hEquivariant E a g hU

theorem combination_action_of_combined_laws : CombinationActionReduction := fun _ _ => combination_action_laws

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.CombinationActionLaws
