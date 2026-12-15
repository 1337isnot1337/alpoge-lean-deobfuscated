/- Reading edition
Establishes reassociation equivalences, regular representation of selection matrices,
infimum compatibility of comaps, and additivity of the score over stacked subobjects.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.R.RationalVolumeOfMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
open AuxiliaryTheory

namespace Stacking

def prodReassocEquiv (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section OptionEquivalence
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem reg_selection_matrix {κ ι : Type} (f : κ → ι) : reg2 b (selectionMatrix L f) = selectionMatrix ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [reg2, selectionMatrix, hi, hc]

theorem equivMatrix_eq_selectionMatrix_symm (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : equivMatrix R e = selectionMatrix R e.symm := by
  ext k i
  unfold equivMatrix selectionMatrix
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end OptionEquivalence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem inf_comap2 {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).comap2 t = s.inf fun j => (X j).comap2 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, SubmoduleModel.Sub.comap_inf2, ih]

theorem e_stack {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (SubmoduleModel.Sub.stack A) = ArithmeticModel.perm_matrix (prodReassocEquiv κ h.D J) (SubmoduleModel.Sub.stack fun j => h.e κ (A j)) := by
  have hSelectionInvMul : selectionMatrix ℚ ⇑(prodReassocEquiv κ h.D J).symm * selectionMatrix ℚ ⇑(prodReassocEquiv κ h.D J) = 1 := by
    rw [selection_mul_selection, show (⇑(prodReassocEquiv κ h.D J) ∘ ⇑(prodReassocEquiv κ h.D J).symm) = id from
      funext (prodReassocEquiv κ h.D J).apply_symm_apply, selection_id]
  have hst : selectionMatrix ℚ ⇑(prodReassocEquiv κ h.D J) * selectionMatrix ℚ ⇑(prodReassocEquiv κ h.D J).symm = 1 := by
    rw [selection_mul_selection, show (⇑(prodReassocEquiv κ h.D J).symm ∘ ⇑(prodReassocEquiv κ h.D J)) = id from
      funext (prodReassocEquiv κ h.D J).symm_apply_apply, selection_id]
  show _ = SubmoduleModel.Sub.map (equivMatrix ℚ (prodReassocEquiv κ h.D J)) (SubmoduleModel.Sub.stack fun j => h.e κ (A j))
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap A, map_finset_inf, equivMatrix_eq_selectionMatrix_symm, SubmoduleModel.Sub.map_eq_comap_of_inverse hSelectionInvMul hst,
    SubmoduleModel.Sub.pi_eq_finset_inf_comap (fun j => h.e κ (A j)), inf_comap2]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).comap2 (selectionMatrix L fun i => (i, j))) = _
  rw [h.baseCompat2, reg_selection_matrix, SubmoduleModel.Sub.comap_comap2, selection_mul_selection]
  rfl

end Stacking

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem generated_stack {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.Generated (A j)) : h.W.Generated (SubmoduleModel.Sub.stack A) :=
  SubmoduleModel.Generated.stack hA

theorem score_stack {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.Generated (A j)) : h.normalizedDegreeScore (SubmoduleModel.Sub.stack A) = ∑ j, h.normalizedDegreeScore (A j) := by
  have hw : ∀ j, h.A.Generated (h.e κ (A j)) := fun j => h.generated_e (A j) (hA j)
  unfold Ext.normalizedDegreeScore
  rw [Stacking.e_stack h.toExt A, h.deg.reindex _ _ (SubmoduleModel.Generated.stack hw), h.deg.deg_stack hw, Finset.sum_div]

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
