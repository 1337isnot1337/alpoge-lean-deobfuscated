/- Reading edition
Shows that an algebraic number fixed by every automorphism of the algebraic numbers fixing
a given subfield belongs to that subfield.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic.AlgebraicNumberDescent

open Filter Height

theorem mem_base_of_galois_fixed (k : ComplexSubfield) {z : AlgNumbers} (h : ∀ g : absoluteGaloisGroup k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end AbelianVarietyArithmetic.AlgebraicNumberDescent
