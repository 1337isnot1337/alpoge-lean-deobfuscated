/- Reading edition
Constructs a number subfield containing the elements fixed by the specified automorphisms
with logarithmic absolute discriminant at most twice the cubed ambient degree times Ω.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.D.DiscriminantFixedFieldBound
import P.AdditionalResults.D.DiscriminantBoundsFromRamification
import P.AdditionalResults.D.DiscriminantPrimeExponentBound
set_option autoImplicit false

open CanonicalHeights2.P.DiscriminantFixedFieldBound in
theorem CanonicalHeights2.P.exists_subfield_discr_bound_of_fixed : CanonicalHeights2.FixedSubfieldDiscriminantBound := by
  intro k Ω _ h0
  refine reduction_main (I := fun p s => ∃ v, CanonicalHeights2.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => CyclicIsogenyBounds.F.DiscriminantEstimates.discr_factorization_le_degree_sq) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := exists_numberField_bot_discr_eq_one
  have := Fact.mk hp
  by_contra n
  refine FieldOfDefinitionBounds.not_dvd_discr_of_unramified2 (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := sum_product_of_injective_placement hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
