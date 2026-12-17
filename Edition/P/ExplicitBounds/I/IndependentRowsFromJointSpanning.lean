/- Reading edition
Assuming every vector is a combination of rows of two rational matrices, shows
that their combined rows span the ambient space. It selects rows forming a square
matrix with nonzero determinant. The name importedIteratedJumpAckermannBound is
only the combined row family. No iteration, Ackermann function, or bound appears
in that definition.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate

namespace NonsingularRowSelection

def importedIteratedJumpAckermannBound {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ) (ν : Matrix (Fin r') σ ℚ) :
    Fin s' ⊕ Fin r' → σ → ℚ :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_combined_rows_eq_top {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ)
    (ν : Matrix (Fin r') σ ℚ) (h : ∀ z : σ → ℚ, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span ℚ (Set.range (importedIteratedJumpAckermannBound A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end NonsingularRowSelection

open NonsingularRowSelection in
theorem exists_nonsingular_row_selection : NonsingularRowSelection := by
  intro σ _ _ s' r' A ν h
  obtain ⟨κ, a, -, hSpanEq, hli⟩ := exists_linearIndependent' ℚ (importedIteratedJumpAckermannBound A ν)
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (importedIteratedJumpAckermannBound A ν ∘ a)) := by
    rw [hSpanEq, span_combined_rows_eq_top A ν h]
  let e : σ ≃ κ := (Pi.basisFun ℚ σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent ℚ
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (importedIteratedJumpAckermannBound A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, importedIteratedJumpAckermannBound]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end ArithBounds.ProjectiveEstimates.TransferCertificate
