/- Reading edition
Realizes a finite tuple in a number field as the image of a tuple generating a smaller or
equal number field over ℚ.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

namespace ArithmeticResults.SumProduct2

theorem exists_generating_tuple_embedding : DescendToGeneratedField := by
  intro K _ _ k u
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range u)
  have hmem : ∀ j, u j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  refine ⟨E, inferInstance, NumberField.of_intermediateField E, E.val.toRingHom,
    fun j => ⟨u j, hmem j⟩, fun j => rfl, ?_⟩
  apply IntermediateField.map_injective E.val
  have himage : E.val '' Set.range (fun j => (⟨u j, hmem j⟩ : E)) = Set.range u := by
    rw [← Set.range_comp]
    rfl
  rw [IntermediateField.adjoin_map, himage]
  ext x
  simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

end ArithmeticResults.SumProduct2
