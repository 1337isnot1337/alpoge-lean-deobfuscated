/- Reading edition
Finds a finite intermediate field of degree at most a subgroup’s index when that subgroup
contains the fixing subgroup of a finite extension.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

theorem exists_finite_field_degree_le_index {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : E.fixingSubgroup ≤ S) :
    ∃ F' : IntermediateField F (AlgebraicClosure F), FiniteDimensional F F' ∧
      finrank F F' ≤ S.index ∧ F'.fixingSubgroup ≤ S := by
  have hOpenS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hS E.fixingSubgroup_isOpen
  have hFixingEq : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen hOpenS⟩
  have hfin : finrank F (IntermediateField.fixedField S) = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hFixingEq]
  have hFixingIndexNeZero : E.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have hIndexNeZero2 : S.index ≠ 0 := fun h0 =>
    hFixingIndexNeZero (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hS))
  have : FiniteDimensional F (IntermediateField.fixedField S) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.pos_of_ne_zero hIndexNeZero2)
  exact ⟨IntermediateField.fixedField S, this, hfin.le, hFixingEq.le⟩

end ArithmeticResults.DegreeTheory
