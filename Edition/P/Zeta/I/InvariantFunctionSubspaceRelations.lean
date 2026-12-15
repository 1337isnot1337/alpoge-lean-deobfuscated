/- Reading edition
Shows how subgroup inclusion and joins affect left invariant functions, proves stability
under right translation, and relates fixing subgroups in field towers.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces

@[expose] public section

namespace ZetaTheory.ZetaQuotients

variable {G : Type*} [Group G]

theorem left_invariant_functions_antitone {H H' : Subgroup G} (h : H ≤ H') : inducedFunction H' ≤ inducedFunction H :=
  fun f hf x hx g => hf x (h hx) g

theorem left_invariant_inf_eq_sup (H₁ H₂ : Subgroup G) :
    inducedFunction H₁ ⊓ inducedFunction H₂ = inducedFunction (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨left_invariant_functions_antitone le_sup_left hf, left_invariant_functions_antitone le_sup_right hf⟩

theorem right_regular_preserves_left_invariant (H : Subgroup G) (g : G) : ∀ f ∈ inducedFunction H, rightRegularRepresentation g f ∈ inducedFunction H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem left_invariant_of_right_fixed (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, rightRegularRepresentation x f = f) :
    f ∈ inducedFunction H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem fixing_subgroup_le_of_tower {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    fixingSubgroup3 L M ≤ fixingSubgroup3 K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem fixing_subgroup_eq_embedded {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : fixingSubgroup3 K M = embeddedFixingSubgroup K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end ZetaTheory.ZetaQuotients
