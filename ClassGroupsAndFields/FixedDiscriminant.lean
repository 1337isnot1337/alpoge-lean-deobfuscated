import ClassGroupsAndFields.Basic

/-!
# A fixed discriminant

Reading edition of project 11, `P.M50657` (lines 11–23). If `|disc K| = D`, every prime
dividing `disc K` divides `D`. The fields of absolute discriminant `D` thus form a subfamily of
the fields unramified outside `m = D`, and the same bound applies.
-/

namespace ClassGroupsAndFieldsReading

open NumberField Module

-- Project 11 · P.M50657 · lines 11–15
theorem fixedDiscriminant_subset_unramifiedOutside (d D : ℕ) :
    {K : EmbeddedField | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

-- Project 11 · P.M50657 · lines 19–23
theorem multiplicity_of_unramifiedOutside : MultiplicityOfUnramifiedOutside := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := fixedDiscriminant_subset_unramifiedOutside d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ClassGroupsAndFieldsReading
