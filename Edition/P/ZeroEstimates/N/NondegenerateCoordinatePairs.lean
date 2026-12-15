/- Reading edition
Proves that any two distinct coordinates of a nondegenerate finite family form a
nondegenerate pair.
-/

module
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.LowerBound.CoordinatePairs
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_pair_of_ne3 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, SampleDomain → Γ γ) (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : Uniform2 (pair2 (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := Locality.nondegenerate_comp_equiv hX e
  exact Locality.nondegenerate_fst_of_pair (E' := fun o => (e fun γ => X γ o).2) h

end ZeroEstimates.Field.Quantitative2.LowerBound.CoordinatePairs
