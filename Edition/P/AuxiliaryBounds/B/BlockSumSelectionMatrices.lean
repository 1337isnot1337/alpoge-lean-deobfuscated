/- Reading edition
Proves compatibility of block sums with block-diagonal matrices, selection matrices under
casting, regular representation and reduction, and reduction maps on block sums.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.ZeroEstimates.R.RegularRepresentationAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace SubMap

theorem blockSum_map_fromBlocks {R : Type} [CommRing R] {M : SubmoduleModel R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.blockSum B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).blockSum (B.map u) := by
  ext y
  simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_prod2]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [arithmeticAction_fromBlocks]
      simp only [Sum.elim_inl, arithmeticAction_zero_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [arithmeticAction_fromBlocks]
      simp only [Sum.elim_inr, arithmeticAction_zero_apply, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, hcy⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [arithmeticAction_fromBlocks]
      simp only [Sum.elim_inl, arithmeticAction_zero_apply, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [arithmeticAction_fromBlocks]
      simp only [Sum.elim_inr, arithmeticAction_zero_apply, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun hcy k

theorem castMatrix_selectionMatrix (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : intMatrixCast K (selectionMatrix ℤ f) = selectionMatrix K f := by
  ext k i
  simp only [intMatrixCast, selectionMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem reg_selectionMatrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : reg2 b (selectionMatrix L f) = selectionMatrix ℚ (Prod.map f id) := by
  ext p q
  simp only [reg2, selectionMatrix]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem red_map_selectionMatrix (A : ArithmeticModel) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (selectionMatrix ℚ f)) = (A.red P Z).map (selectionMatrix _ f) := by
  have h1 := (A.red_shift_bounds P (selectionMatrix ℤ f) Z).1
  have h2 := (A.red_shift_bounds P (selectionMatrix ℤ f.symm) (Z.map (selectionMatrix ℚ f))).1
  simp only [castMatrix_selectionMatrix] at h1 h2
  rw [SubmoduleModel.Sub.map_map2, selection_mul_selection, Equiv.self_comp_symm, selection_id, SubmoduleModel.Sub.map_one2] at h2
  refine le_antisymm ?_ h1
  have h3 := SubmoduleModel.Sub.map_mono2 (selectionMatrix _ f) h2
  rwa [SubmoduleModel.Sub.map_map2, selection_mul_selection, Equiv.symm_comp_self, selection_id, SubmoduleModel.Sub.map_one2] at h3

end SubMap

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem embed_blockSum {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : DimensionMeasure.W.M.Sub κ) (S' : DimensionMeasure.W.M.Sub κ') :
    DimensionMeasure.e (κ ⊕ κ') (S.blockSum S') =
      ((DimensionMeasure.e κ S).blockSum (DimensionMeasure.e κ' S')).map (selectionMatrix ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (s := selectionMatrix ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [selection_mul_selection, Equiv.symm_comp_self, selection_id])
    (by rw [selection_mul_selection, Equiv.self_comp_symm, selection_id])]
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, DimensionMeasure.baseCompat2, DimensionMeasure.baseCompat2, SubMap.reg_selectionMatrix, SubMap.reg_selectionMatrix]
  ext x
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_prod2]
  exact Iff.rfl

theorem blockDiagonal_mul_selection_eq_fromBlocks {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    blockDiagonalMatrix ω ι (κ ⊕ κ') * selectionMatrix (algClosureZMod P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (blockDiagonalMatrix ω ι κ) 0 0 (blockDiagonalMatrix ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [selectionMatrix, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [blockDiagonalMatrix, Matrix.fromBlocks]
  · intro p _ hp
    simp only [selectionMatrix]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem reduceSub_blockSum (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : DimensionMeasure.W.M.Sub κ) (S' : DimensionMeasure.W.M.Sub κ') :
    DimensionMeasure.reduceSub2 ω ι (S.blockSum S') = (DimensionMeasure.reduceSub2 ω ι S).blockSum (DimensionMeasure.reduceSub2 ω ι S') := by
  simp only [ScalarExtensionData2.reduceSub2]
  rw [DimensionMeasure.embed_blockSum S S', SubMap.red_map_selectionMatrix, A.red_add, SubmoduleModel.Sub.map_map2, blockDiagonal_mul_selection_eq_fromBlocks ω ι,
    SubMap.blockSum_map_fromBlocks]

end ScalarExtensionData2

end ZeroEstimates.Field
