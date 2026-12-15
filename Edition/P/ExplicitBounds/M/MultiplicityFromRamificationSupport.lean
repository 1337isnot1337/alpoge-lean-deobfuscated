/- Reading edition
Uses the prime divisors of a fixed absolute discriminant to deduce a multiplicity bound
from a restricted ramification count.
-/

import P.ExplicitBounds.F.FieldCountingReductionStatements

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions
open NumberField Module CountingFields2

namespace DiscriminantSupport

theorem discr_fiber_subset_unramified_outside (d D : ℕ) :
    {K : EmbeddedNumberField | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end DiscriminantSupport

theorem multiplicity_of_unramified_outside : MultiplicityFromUnramifiedOutside := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := DiscriminantSupport.discr_fiber_subset_unramified_outside d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ArithBounds.CountingFieldsBounds2.FieldCountReductions
