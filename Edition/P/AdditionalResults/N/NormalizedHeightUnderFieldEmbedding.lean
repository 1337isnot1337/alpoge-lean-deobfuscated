/- Reading edition
Proves that the height of an embedded finite tuple equals its logarithmic height divided
by the degree of the source number field over ℚ.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
set_option autoImplicit false

open Module in
theorem CanonicalHeights2.P.height_embedding_eq_log_height_div : CanonicalHeights2.HeightNormalization := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold CanonicalHeights2.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (SupplementaryConditions.logHouse_comp_ringHom _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights2.GroundField) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (SupplementaryConditions.logHouse_comp_ringHom (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg SupplementaryConditions.logHouse (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (SupplementaryConditions.logHouse_comp_ringHom (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights2.GroundField) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
