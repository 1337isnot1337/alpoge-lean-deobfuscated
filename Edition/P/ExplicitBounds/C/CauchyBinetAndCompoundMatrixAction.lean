/- Reading edition
Proves the Cauchy–Binet formula by grouping index maps by their image subset, summing
over permutations within each subset, and discarding non-injective maps. It then derives
multiplication, identity, and wedge action laws for compound matrices.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem subset_enumeration_strict_mono (I : Fin (n.choose s)) : StrictMono (minorIndices n s I) := by
  unfold minorIndices
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem range_subset_enumeration (I : Fin (n.choose s)) :
    Set.range (minorIndices n s I) = (((fixedCardSubsetEquivFin n s).symm I).1 : Set (Fin n)) := by
  unfold minorIndices
  exact Finset.range_orderEmbOfFin _ _

theorem det_mul_eq_sum_row_selections (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_submatrix_zero_of_not_injective (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hIndicesNe⟩ := h
  exact det_zero_of_row_eq hIndicesNe (by funext k; simp [hij])

theorem sum_permutations_eq_mul_minors (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem subset_perm_composition_injective :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => minorIndices n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (minorIndices n s I) = Set.range (minorIndices n s J) := by
    rw [← σ.surjective.range_comp (minorIndices n s I), ← τ.surjective.range_comp (minorIndices n s J), h]
  have hIJ : I = J := by
    apply (fixedCardSubsetEquivFin n s).symm.injective
    rw [range_subset_enumeration, range_subset_enumeration] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((subset_enumeration_strict_mono I).injective hi)
  subst hst
  rfl

theorem exists_subset_perm_of_injective {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), minorIndices n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (fixedCardSubsetEquivFin n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, minorIndices n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (minorIndices n s I) := by
      rw [range_subset_enumeration, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem cauchy_binet (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (minorIndices n s I)).det * (B.submatrix (minorIndices n s I) id).det := by
  rw [det_mul_eq_sum_row_selections]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (minorIndices n s I)).det * (B.submatrix (minorIndices n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((minorIndices n s I ∘ σ) i)) * (B.submatrix (minorIndices n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← sum_permutations_eq_mul_minors A B (minorIndices n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((minorIndices n s p.1 ∘ p.2) i)) * (B.submatrix (minorIndices n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ subset_perm_composition_injective _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := exists_subset_perm_of_injective hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_submatrix_zero_of_not_injective B hi, mul_zero]

theorem compound_matrix_mul (M N : Matrix (Fin n) (Fin n) R) :
    compoundMatrix s (M * N) = compoundMatrix s M * compoundMatrix s N := by
  ext I J
  simp only [compoundMatrix, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, cauchy_binet]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem compound_matrix_one : compoundMatrix s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [compoundMatrix]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (minorIndices n s I) (minorIndices n s I) = 1 := by
      ext a b
      simp [one_apply, (subset_enumeration_strict_mono I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (minorIndices n s I) ⊆ Set.range (minorIndices n s J) := by
      intro hs
      rw [range_subset_enumeration, range_subset_enumeration, Finset.coe_subset] at hs
      apply h
      apply (fixedCardSubsetEquivFin n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((fixedCardSubsetEquivFin n s).symm J).2.trans ((fixedCardSubsetEquivFin n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem wedge_mul_vec_eq_compound_mul_vec (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    wedge2 (fun b => M *ᵥ u b) = compoundMatrix s M *ᵥ wedge2 u := by
  funext I
  have key : wedge2 (fun b => M *ᵥ u b) I =
      (M.submatrix (minorIndices n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [wedge2]
    congr 1
  rw [key, cauchy_binet]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [compoundMatrix, wedge2, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem compound_matrix_action_laws : CompoundMatrixFunctorial := fun _ _ _ _ M N =>
  ⟨compound_matrix_mul M N, compound_matrix_one, fun u => wedge_mul_vec_eq_compound_mul_vec M u⟩

end ArithBounds.SubspaceTheorem2
