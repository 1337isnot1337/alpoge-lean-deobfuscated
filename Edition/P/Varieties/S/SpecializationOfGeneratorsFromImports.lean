/- Reading edition
Proves that generating families over a base change admit specializations along algebra
maps to the base field that preserve generation and polynomial relations, given a finite
exceptional set.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.G.GraphSubringSpecialization
set_option autoImplicit false
namespace ProjectiveVarieties2.B

theorem spec_of_foundations : ImportedFoundations → Spec := fun o E Ω R R' _ _ _ _ _ _ _ _ _ j fg li => by
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[E] R' := ⟨j, li.1⟩
  have g : UniformBounds2.FinitenessOverClosure E R := fun a h => IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one E a
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible h.isIntegral)))
  exact WeightedSlTwoNormEstimate.exists_specialization_preserving_relations3 j' ((o.toTensor2.1 E Ω R' R j' fg g li.2).2.1 _ _ (Module.Basis.ofVectorSpace E R).linearIndependent) li.2.1 fg

end ProjectiveVarieties2.B
