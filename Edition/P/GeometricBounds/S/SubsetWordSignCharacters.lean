/- Reading edition
Uses sign characters sending one involutive generator to −1 to show proper nonempty subset
words are not powers of the full word, and that ordered subsets split the full word.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private noncomputable def generatorSignHom (i : Fin d) : InvolutionGroup d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem sign_hom_gen (i k : Fin d) : generatorSignHom i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem sign_hom_word (i : Fin d) (l : List (Fin d)) :
    generatorSignHom i (wordProduct2 l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [wordProduct2]
  | cons a l ih =>
    have hw : wordProduct2 (a :: l) = gen a * wordProduct2 l := by simp [wordProduct2]
    rw [hw, map_mul, ih, sign_hom_gen, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem sign_hom_subset_word (i : Fin d) (P : Finset (Fin d)) :
    generatorSignHom i (subsetWord P) = if i ∈ P then -1 else 1 := by
  rw [subsetWord, sign_hom_word]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem subset_word_properties : SubsetWordProperties := by
  intro d P
  refine ⟨fun hExistsIdx huniv hmem => ?_, fun hConverse => ?_⟩
  · obtain ⟨i, hi⟩ := hExistsIdx
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (generatorSignHom i) hn
    have hj' := congrArg (generatorSignHom j) hn
    rw [map_zpow, sign_hom_subset_word, sign_hom_subset_word] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have hFilterPerm := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine hFilterPerm.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact hConverse a ha b hb
    have hFilterUniv : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [subsetWord, subsetWord, subsetWord, wordProduct2, wordProduct2, wordProduct2, hFilterUniv, ← List.prod_append, ← List.map_append,
      hsplit]

end ArithmeticCore.MilnorWood2.Order
