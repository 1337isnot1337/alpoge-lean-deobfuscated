/- Reading edition
Identifies embedded fixing subgroups with those of mapped fields and proves that field
joins become intersections and, under Galois hypotheses, intersections become joins.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces

@[expose] public section

namespace ZetaTheory.ZetaQuotients

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem embedded_fixing_eq_map_fixing (K : IntermediateField ℚ M₀) :
    embeddedFixingSubgroup K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem embedded_fixing_sup (K₁ K₂ : IntermediateField ℚ M₀) :
    embeddedFixingSubgroup (K₁ ⊔ K₂) M = embeddedFixingSubgroup K₁ M ⊓ embeddedFixingSubgroup K₂ M := by
  simp only [embedded_fixing_eq_map_fixing, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem embedded_fixing_inf [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    embeddedFixingSubgroup (K₁ ⊓ K₂) M = embeddedFixingSubgroup K₁ M ⊔ embeddedFixingSubgroup K₂ M := by
  have hMapInfEq : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [embedded_fixing_eq_map_fixing, embedded_fixing_eq_map_fixing,
    embedded_fixing_eq_map_fixing, hMapInfEq]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end ZetaTheory.ZetaQuotients
