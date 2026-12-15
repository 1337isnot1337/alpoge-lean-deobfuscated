/- Reading edition
Shows that lower triangular matrices map a monotone tensor product of subspaces into
itself, and that with nonzero diagonal the preimage of that product is exactly the
product.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

namespace AuxiliaryTheory.LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem matrix_apply_eq_sum_smul_const (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => act2 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [arithmeticAction_apply, Finset.sum_apply]

theorem map_sigmaTensor_le_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (productSub U).map T ≤ productSub U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff U _).2 fun i => ?_
  rw [matrix_apply_eq_sum_smul_const]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((mem_sigmaTensor_iff U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem comap_sigmaTensor_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (productSub U).comap2 T = productSub U := by
  refine le_antisymm (fun x hx => (mem_sigmaTensor_iff U x).2 fun i => ?_)
    fun x hx => map_sigmaTensor_le_of_lowerTriangular hU hT ⟨x, hx, rfl⟩
  have hy := (mem_sigmaTensor_iff U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [matrix_apply_eq_sum_smul_const, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end AuxiliaryTheory.LocalModels
