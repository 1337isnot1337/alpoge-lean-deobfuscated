/- Reading edition
Shows every function field element is fixed by automorphisms fixing some finite set of
algebraic numbers, so finitely many elements are defined over a sufficiently large number
field.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace finite_field_model_step_holds

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ}
  (C : GaloisEquivariantPlaneModel F K n)

def finiteSupportSubfield : IntermediateField Qbar K where
  carrier := {x | ∃ Z : Finset Qbar, ∀ γ : Qbar ≃ₐ[F] Qbar, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, hDataZ⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, hDataZ γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, hDataZ⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, hDataZ γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.hFixed66, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, hDataZ⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, hDataZ γ hγ]⟩

theorem fixedField_eq_top : finiteSupportSubfield C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.coeff_bounds2.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end finite_field_model_step_holds

theorem finite_field_model_step_holds : FiniteFieldModelStep := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset Qbar, ∀ γ : Qbar ≃ₐ[F] Qbar, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ finite_field_model_step_holds.finiteSupportSubfield C := by
      rw [finite_field_model_step_holds.fixedField_eq_top]; exact IntermediateField.mem_top
    exact hφ
  choose Z hDataZ using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply hDataZ φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
