/- Reading edition
For monotone U and lower triangular T, proves (productSub U).map T ≤ productSub
U. If every T i i ≠ 0, induction proves (productSub U).comap2 T = productSub U.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

namespace AuxiliaryTheory.LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem map_productSub_le_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j =
    0) : (productSub U).map T ≤ productSub U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_productSub_iff U _).2 fun i => ?_
  have e : (fun _ : Unit => matrixAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [matrixAction]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_productSub_iff U x).1 hx j))

theorem comap_productSub_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (productSub U).comap2 T = productSub U := by
  refine le_antisymm (fun x hx => (mem_productSub_iff U x).2 fun i => ?_) fun x hx =>
      map_productSub_le_of_lowerTriangular hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => matrixAction M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [matrixAction, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((mem_productSub_iff U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end AuxiliaryTheory.LocalModels
