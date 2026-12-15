/- Reading edition
Shows that elements of the algebraic closure of ℚ in ℂ fixed by every automorphism fixing
an intermediate field belong to that field, via infinite Galois theory.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

private theorem isGalois_algebraicClosure : IsGalois ℚ AlgebraicNumbers2 :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ AlgebraicNumbers2, IsAlgClosure.normal ℚ AlgebraicNumbers2⟩

theorem galois_fixed_implies_mem : GaloisFixedImpliesMem := by
  intro L x hx
  have := isGalois_algebraicClosure
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
