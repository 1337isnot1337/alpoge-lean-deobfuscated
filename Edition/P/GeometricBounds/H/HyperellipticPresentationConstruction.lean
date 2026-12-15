/- Reading edition
Constructs a hyperelliptic presentation inside an algebraic closure of a rational function
field and verifies that the two chosen elements generate their field.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace hyperelliptic_presentation_exists

theorem adjoin_pair_in_adjoin_eq_top {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (a b : Ω) :
    adjoin k {(⟨a, subset_adjoin k _ (by simp)⟩ : adjoin k ({a, b} : Set Ω)),
      ⟨b, subset_adjoin k _ (by simp)⟩} = ⊤ := by
  apply map_injective (adjoin k ({a, b} : Set Ω)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, Set.image_pair]
  rfl

end hyperelliptic_presentation_exists

theorem hyperelliptic_presentation_exists : HyperellipticPresentationExists := by
  intro k _ G
  let x0 : AlgebraicClosure (RatFunc k) := algebraMap (RatFunc k) _ RatFunc.X
  obtain ⟨sqrtRoot, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x0 G) two_pos
  let E := adjoin k ({x0, sqrtRoot} : Set (AlgebraicClosure (RatFunc k)))
  refine ⟨E, inferInstance, inferInstance, ⟨x0, subset_adjoin k _ (by simp)⟩,
    ⟨sqrtRoot, subset_adjoin k _ (by simp)⟩, ?_, ?_, hyperelliptic_presentation_exists.adjoin_pair_in_adjoin_eq_top x0 sqrtRoot⟩
  · have h1 : Transcendental k x0 :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
        RatFunc.transcendental_X
    exact fun h ↦ h1 ((isAlgebraic_algHom_iff E.val E.val.injective).2 h)
  · apply Subtype.val_injective
    rw [IntermediateField.coe_pow]
    change sqrtRoot ^ 2 = E.val (aeval _ G)
    rw [← aeval_algHom_apply]
    exact hy0

end ArithmeticCore.MilnorWood2.Algebra3
