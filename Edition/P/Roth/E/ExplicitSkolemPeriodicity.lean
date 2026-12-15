/- Reading edition
Keeps the same positive period when increasing the cutoff to the explicit first-zero
bound. Two indices strictly above this bound with the same residue agree on whether their
terms vanish.
-/

import P.Roth.E.ExplicitSkolemFactorialBound

namespace ArithmeticCore.Roth2.Subspace2

theorem explicitZeroPeriodicityProof : SkolemZerosPeriodic2 skolemPeriod2 skolemExplicit2 := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := skolem_periodicity_of_bounds explicitRecBound cubicDegreeBound explicit_rec_bound_valid cube_bound_valid
    N M c u0 hc hu
  have h1 := ExplicitConstantsForm2.skolem_bound_le_explicit N M
  unfold finalZeroBound at h1
  have hB : cumulativeBound explicitRecBound cubicDegreeBound N M ≤ skolemExplicit2 N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end ArithmeticCore.Roth2.Subspace2
