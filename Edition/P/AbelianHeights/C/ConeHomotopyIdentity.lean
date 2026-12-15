/- Reading edition
Computes coefficients of a vertex-based cone homotopy and of the alternating Čech
differential, proves a sign-swap identity, and deduces that differential and homotopy
anticommute to the identity.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma coeff_coneHomotopy (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → LaurentRing ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (cechHomotopy vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma coeff_cechDifferential (c : Finset ι → κ → LaurentRing ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (cechDiff c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [cechDiff, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma sign_insert_erase_swap {J : Finset ι} {j v : ι} (hj : j ∈ J) (hWitness : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have hNe49 : j ≠ v := fun h => hWitness (h ▸ hj)
  have hCardInsert : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [hWitness])
    · rfl
  have hCardEraseFilter : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [hCardInsert, ← hCardEraseFilter]
  rcases hNe49.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem cone_homotopy_identity : HomotopyIdentitySmall := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_cechDifferential,
    coeff_coneHomotopy]
  by_cases hWitness : vertex a ∈ J
  · rw [ite_eq_left hWitness, add_zero, Finset.sum_eq_single_of_mem _ hWitness]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hWitness, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ hNe49
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm hNe49, hWitness⟩), smul_zero]
  · rw [ite_eq_right hWitness, Finset.sum_insert hWitness, Finset.erase_insert hWitness, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have hNe49 : vertex a ≠ j := fun h => hWitness (h ▸ hj)
    rw [ite_eq_right fun h => hWitness (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne hNe49,
      smul_smul, smul_smul, sign_insert_erase_swap hj hWitness, neg_smul, add_neg_cancel]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
