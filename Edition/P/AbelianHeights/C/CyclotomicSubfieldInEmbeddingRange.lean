/- Reading edition
Shows that when an embedding of a field into ℂ hits the chosen root of unity, the whole
associated cyclotomic subfield lies in the range of that embedding.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem cyclotomic_subfield_le_range : cyclotomicSubfieldInRange := by
  intro M L _ i ζ hζ x hx
  have hle : levelSquaredCyclotomicField M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end ArithmeticCore.AbelianHeights2
