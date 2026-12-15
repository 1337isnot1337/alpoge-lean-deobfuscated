/- Reading edition
Shows that every finite subset of a number field’s algebraic closure lies in a finite
Galois extension of the number field.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem exists_finite_galois_field_containing_finset (F : Type) [Field F] [NumberField F]
    (S : Finset (AlgebraicClosure F)) :
    ∃ L : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L ∧ IsGalois F L ∧ ∀ x ∈ S, x ∈ L := by
  let M := FiniteGaloisIntermediateField.adjoin F (S : Set (AlgebraicClosure F))
  exact ⟨M.toIntermediateField, M.finiteDimensional, M.isGalois,
    fun x hx => FiniteGaloisIntermediateField.subset_adjoin F (S : Set (AlgebraicClosure F)) hx⟩

end ArithmeticResults
