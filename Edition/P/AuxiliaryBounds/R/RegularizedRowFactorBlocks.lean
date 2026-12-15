/- Reading edition
Shows regularization commutes with the binomial row factor up to reindexing and describes
the extension of a block sum with a full first block.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.S.ShiftedBaseLatticeProperties
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.M.MatrixGraphSubobjectDegree

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace RowFactorRegularization


theorem equiv_matrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    equivMatrix ℚ f * equivMatrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section weightedSimplex
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem reg_selection_matrix_inl : reg2 b (selectionMatrix L (Sum.inl : κ → κ ⊕ κ')) =
    selectionMatrix ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * equivMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply]
    · simp [reg2, selectionMatrix, equivMatrix]
  · intro x _ hx
    simp [selectionMatrix, hx]
  · simp

theorem reg_selection_matrix_inr : reg2 b (selectionMatrix L (Sum.inr : κ' → κ ⊕ κ')) =
    selectionMatrix ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * equivMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [reg2, selectionMatrix, equivMatrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply]
  · intro x _ hx
    simp [selectionMatrix, hx]
  · simp

end weightedSimplex

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem e_block_sum2 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticModel.perm_matrix, ArithmeticModel.blockSum2]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (s := equivMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, h.baseCompat2, h.baseCompat2, SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_comap2,
    SubmoduleModel.Sub.comap_comap2, reg_selection_matrix_inl, reg_selection_matrix_inr]


theorem reg_binomialRowFactor {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    reg2 ω (SupportReduction.binomialRowFactor t) =
      (SupportReduction.binomialRowFactor (reg2 ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [reg2, SupportReduction.binomialRowFactor]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [reg2, SupportReduction.binomialRowFactor, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [reg2, SupportReduction.binomialRowFactor, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [reg2, SupportReduction.binomialRowFactor, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [reg2, SupportReduction.binomialRowFactor, Matrix.one_apply, Finsupp.single_apply]

theorem extension_blockSum_top (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticModel.blockSum2 ⊤ (h.e κ' S')) := by
  rw [e_block_sum2, map_top]

end RowFactorRegularization

end ZeroEstimates.Field
