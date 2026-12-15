/- Reading edition
Shows the normalized degree score of generated subobjects is nonpositive, additive on
block sums, and invariant under reindexing equivalences and the renaming group action.
-/

module
public import P.AuxiliaryBounds.G.GaloisAutomorphismMatrices
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.R.RationalVolumeOfMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace FamilyScore

section OptionEquivalence
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem reg_selection_matrix {κ ι : Type} (f : κ → ι) : reg2 b (selectionMatrix L f) = selectionMatrix ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [reg2, selectionMatrix, hi, hc, Finsupp.single_apply]

theorem equivMatrix_eq_selectionMatrix_symm (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : equivMatrix R e = selectionMatrix R e.symm := by
  ext k i
  unfold equivMatrix selectionMatrix
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end OptionEquivalence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_slotIndex : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem e_block_sum3 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ' S')) := by
  have hSelectionMulSymm : selectionMatrix ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * selectionMatrix ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [selection_mul_selection, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, selection_id]
  have hst : selectionMatrix ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * selectionMatrix ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [selection_mul_selection, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, selection_id]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = SubmoduleModel.Sub.map (equivMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (SubmoduleModel.Sub.blockSum (h.e κ S) (h.e κ' S'))
  rw [SubmoduleModel.Sub.prod_eq_inf_comap S S', map_inf, h.baseCompat2, h.baseCompat2, reg_selection_matrix, reg_selection_matrix, SubmoduleModel.Sub.prod_eq_inf_comap (h.e κ S),
    equivMatrix_eq_selectionMatrix_symm, Equiv.symm_symm, SubmoduleModel.Sub.map_eq_comap_of_inverse hSelectionMulSymm hst, SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_comap2,
    SubmoduleModel.Sub.comap_comap2, selection_mul_selection, selection_mul_selection, h1, h2]

end FamilyScore

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem frobeniusFamilyScore_nonpos (S : h.W.M.Sub κ) (hS : h.W.Generated S) : h.normalizedDegreeScore S ≤ 0 := by
  unfold normalizedDegreeScore
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.generated_e S hS)) (Nat.cast_nonneg _)

theorem score_blockSum (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    h.normalizedDegreeScore (S.blockSum S') = h.normalizedDegreeScore S + h.normalizedDegreeScore S' := by
  unfold normalizedDegreeScore
  have hW := h.generated_e S hS
  have hW' := h.generated_e S' hS'
  rw [FamilyScore.e_block_sum3, h.deg.reindex _ _ (SubmoduleModel.Generated.blockSum hW hW'), h.deg.blockSum _ _ hW hW', add_div]

theorem score_map_equiv (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.Generated S) :
    h.normalizedDegreeScore (S.map (equivMatrix L σ)) = h.normalizedDegreeScore S := by
  unfold normalizedDegreeScore
  have hm : reg2 h.b (equivMatrix L σ) = equivMatrix ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [FamilyScore.equivMatrix_eq_selectionMatrix_symm, FamilyScore.equivMatrix_eq_selectionMatrix_symm, FamilyScore.reg_selection_matrix]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.generated_e S hS)

theorem score_act (g : finiteRenamingGroup CoordSlot) (S : h.W.M.Sub κ) (hS : h.W.Generated S) :
    h.normalizedDegreeScore ((h.W.act.hom g).app κ S) = h.normalizedDegreeScore S := by
  unfold normalizedDegreeScore
  rw [h.naturality2, h.deg.act g _ (h.generated_e S hS)]

end Ext

end ZeroEstimates.Field
