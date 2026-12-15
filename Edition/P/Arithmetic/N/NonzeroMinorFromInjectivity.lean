/- Reading edition
Shows that injective matrix multiplication forces the rows to span the coordinate space,
then selects independent rows forming a nonsingular square submatrix.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

namespace ArithmeticCore.FixedDegree2
open Module Matrix

namespace InjectiveMatrixHasNonzeroMinor

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem span_rows_eq_top_of_mulVec_injective (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end InjectiveMatrixHasNonzeroMinor

open InjectiveMatrixHasNonzeroMinor in
theorem injective_matrix_has_nonzero_minor : InjectiveMatrixHasNonzeroMinor := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, hSpanEq, hli⟩ := exists_linearIndependent' L M.row
  rw [span_rows_eq_top_of_mulVec_injective M h] at hSpanEq
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli hSpanEq.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end ArithmeticCore.FixedDegree2
