/- Reading edition
Combines the differential basis result for purely transcendental fields with separable
extension compatibility by restricting the generators to their intermediate field.
-/

module
public import P.AbelianHeights.C.CartierAndWittDifferentialStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open KaehlerDifferential

private def coordsInAdjoin {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma adjoin_coords_in_adjoin_eq_top {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (coordsInAdjoin (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma algebraic_independent_coords_in_adjoin {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (coordsInAdjoin (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem deriv_basis_of_separating_basis : DifferentialsFromSeparableTransfer := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (coordsInAdjoin x)
    (algebraic_independent_coords_in_adjoin hB.1) (adjoin_coords_in_adjoin_eq_top x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (coordsInAdjoin x) hE.1 hE.2

end ArithmeticCore.AbelianHeights2
