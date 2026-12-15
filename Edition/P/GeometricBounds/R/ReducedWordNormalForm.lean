/- Reading edition
Shows each element of the involution-generated group has a unique reduced word, by acting
on reduced words through toggling a leading letter and evaluating the orbit of the empty
word.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : InvolutionGroup d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inv (i : Fin d) : (gen i)⁻¹ = (gen i : InvolutionGroup d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem word_product_cons2 (a : Fin d) (l : List (Fin d)) : wordProduct2 (a :: l) = gen a * wordProduct2 l := by
  simp [wordProduct2]

private def reducedPrepend (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem reduced_prepend_involutive (a : Fin d) {l : List (Fin d)} (hl : IsReducedWord l) :
    reducedPrepend a (reducedPrepend a l) = l := by
  match l, hl with
  | [], _ => simp [reducedPrepend]
  | b :: [], _ => by_cases h : b = a <;> simp [reducedPrepend, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [reducedPrepend, Ne.symm hbc]
    · simp [reducedPrepend, h]

private theorem toggle_reduced (a : Fin d) {l : List (Fin d)} (hl : IsReducedWord l) : IsReducedWord (reducedPrepend a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [reducedPrepend]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem eval_toggle (a : Fin d) (l : List (Fin d)) : wordProduct2 (reducedPrepend a l) = gen a * wordProduct2 l := by
  match l with
  | [] => simp [reducedPrepend, wordProduct2]
  | b :: l =>
    simp only [reducedPrepend]
    split_ifs with h
    · subst h
      rw [word_product_cons2, ← mul_assoc, gen_mul_self, one_mul]
    · rw [word_product_cons2]

private def reducedPrependPerm (a : Fin d) : Equiv.Perm {l : List (Fin d) // IsReducedWord l} where
  toFun l := ⟨reducedPrepend a l.1, toggle_reduced a l.2⟩
  invFun l := ⟨reducedPrepend a l.1, toggle_reduced a l.2⟩
  left_inv l := Subtype.ext (reduced_prepend_involutive a l.2)
  right_inv l := Subtype.ext (reduced_prepend_involutive a l.2)

private def reducedWordAction : InvolutionGroup d →* Equiv.Perm {l : List (Fin d) // IsReducedWord l} :=
  PresentedGroup.toGroup (f := reducedPrependPerm) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [reducedPrependPerm, reduced_prepend_involutive i l.2])

private theorem reduced_word_action_gen_apply (a : Fin d) (l : {l : List (Fin d) // IsReducedWord l}) :
    (reducedWordAction (gen a) l).1 = reducedPrepend a l.1 := by
  simp [reducedWordAction, gen, reducedPrependPerm]

private theorem word_action_empty_of_reduced {l : List (Fin d)} (hl : IsReducedWord l) :
    (reducedWordAction (wordProduct2 l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [wordProduct2]
  | cons a l ih =>
    have hl' : IsReducedWord l := (List.isChain_cons.1 hl).2
    rw [word_product_cons2, map_mul, Equiv.Perm.mul_apply, reduced_word_action_gen_apply, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [reducedPrepend, Ne.symm hab]

private theorem eval_normal_form_action (g : InvolutionGroup d) : wordProduct2 (reducedWordAction g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [wordProduct2]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [reduced_word_action_gen_apply i, eval_toggle, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [gen_inv i, map_mul, Equiv.Perm.mul_apply, reduced_word_action_gen_apply i, eval_toggle, ih]

theorem exists_unique_reduced_word : UniqueNormalization := by
  intro d g
  refine ⟨(reducedWordAction g ⟨[], List.isChain_nil⟩).1, ⟨(reducedWordAction g _).2, eval_normal_form_action g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (word_action_empty_of_reduced hl).symm

end ArithmeticCore.MilnorWood2.Order
