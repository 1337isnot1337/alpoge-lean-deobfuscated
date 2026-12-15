/- Reading edition
Transports finite renaming group actions through power equivalences using selection
matrices to establish compatibility with reindexed block sums.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3

open AuxiliaryTheory
open scoped ENNReal

namespace ArithmeticCore.NumberFields

private theorem block_reindex_eq_prod_reindex {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixTensorIdentity n (selectionMatrix ℤ f) = selectionMatrix ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrixTensorIdentity, selectionMatrix, Prod.ext_iff, hj, hi, eq_comm]

private theorem inf_comap_blocks_eq_sum_map {M : SubmoduleModel ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap2 (matrixTensorIdentity n (selectionMatrix ℤ Sum.inl)) ⊓ Y.comap2 (matrixTensorIdentity n (selectionMatrix ℤ Sum.inr)) =
      (X.blockSum Y).map (selectionMatrix ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [block_reindex_eq_prod_reindex, block_reindex_eq_prod_reindex]
  ext y
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_map_reindex, SubmoduleModel.Sub.mem_prod2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : TensorIdentityEquivalence T T' n) (a : T.GroupAction2 (finiteRenamingGroup CoordSlot))

private def transportAction (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_transportAction (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (transportAction h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem equiv_sum_eq_sum_map {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.blockSum B) = ((h.e ι S).blockSum (h.e κ B)).map (selectionMatrix ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, OrderIso.map_inf, h.comap, h.comap, inf_comap_blocks_eq_sum_map]

end Power

theorem action_transports_to_power : PowerActionLift := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := transportAction h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    blockSum := ?_, scale2 := ?_ }, fun g ι _ S => equiv_transportAction h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_transportAction]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_transportAction, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_transportAction]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (transportAction h a g S) (transportAction h a g S')
    rw [equiv_transportAction, equiv_transportAction, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_transportAction, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_transportAction, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_transportAction, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_transportAction, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_transportAction, equiv_sum_eq_sum_map]
    rw [a.map g _ _ (T.sumMem _ (hC hS) _ (hC hB)), a.blockSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_transportAction, h.scale2]
    exact a.scale2 g t _ (hC hS)

end ArithmeticCore.NumberFields
