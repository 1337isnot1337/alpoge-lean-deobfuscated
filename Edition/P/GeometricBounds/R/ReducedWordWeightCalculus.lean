/- Reading edition
Develops calculus for the signed adjacent-letter sum of reduced words, covering
antisymmetry, append and reversal formulas, and agreement with the group weight, assuming
unique normal forms.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private lemma gen_mul_self (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma gen_inv (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (gen_mul_self i)

private lemma word_product_append3 (u v : List (Fin d)) : wordProduct2 (u ++ v) = wordProduct2 u * wordProduct2 v := by
  simp [wordProduct2, List.map_append, List.prod_append]

private lemma word_product_reverse (l : List (Fin d)) : wordProduct2 l.reverse = (wordProduct2 l)⁻¹ := by
  rw [wordProduct2, wordProduct2, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, gen_inv]

private lemma sign_term_antisymm (x y : Option (Fin d)) : exists_power_series_correction y x = -exists_power_series_correction x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [exists_power_series_correction, ← Int.sign_neg]

private lemma word_weight_cons (a : Fin d) (l : List (Fin d)) :
    wordWeight (a :: l) = exists_power_series_correction (some a) l.head? + wordWeight l := by
  cases l with
  | nil => simp [wordWeight, exists_power_series_correction]
  | cons b t => simp [wordWeight]

private lemma fine_coordinates_append (u v : List (Fin d)) :
    wordWeight (u ++ v) = wordWeight u + exists_power_series_correction u.getLast? v.head? + wordWeight v := by
  induction u with
  | nil => simp [wordWeight, exists_power_series_correction]
  | cons a t ih =>
    rw [List.cons_append, word_weight_cons, ih, word_weight_cons a t]
    cases t with
    | nil => simp [wordWeight, exists_power_series_correction]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma fine_coordinates_reverse (l : List (Fin d)) : wordWeight l.reverse = -wordWeight l := by
  induction l with
  | nil => simp [wordWeight]
  | cons a t ih =>
    rw [List.reverse_cons, fine_coordinates_append, ih, List.getLast?_reverse, word_weight_cons a t,
      List.head?_cons, sign_term_antisymm (some a) t.head?, show wordWeight [a] = 0 from rfl]
    ring

private lemma is_reduced_reverse {l : List (Fin d)} (h : IsReducedWord l) : IsReducedWord l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma weight_eq_fine_coordinates (hN : UniqueNormalization) {l : List (Fin d)} (hl : IsReducedWord l) :
    reducedWordWeight (wordProduct2 l) = wordWeight l := by
  have hs := Classical.epsilon_spec (p := fun l' => IsReducedWord l' ∧ wordProduct2 l' = wordProduct2 l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (wordProduct2 l)
  unfold reducedWordWeight
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma exists_common_prefix_distinct_heads (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem word_weight_properties_of_normal_form : WordWeightPropertiesFromNormalForm := by
  intro hN d
  refine ⟨fun l hl => weight_eq_fine_coordinates hN hl, fine_coordinates_append, ?_, exists_common_prefix_distinct_heads, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← word_product_reverse, weight_eq_fine_coordinates hN (is_reduced_reverse hl), weight_eq_fine_coordinates hN hl, fine_coordinates_reverse]
  · intro u v w huv huw hvw
    have hVChain : IsReducedWord v := (List.isChain_append.1 huv).2.1
    have hw : IsReducedWord w := (List.isChain_append.1 huw).2.1
    have hvw' : IsReducedWord (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨is_reduced_reverse hVChain, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have hAppEq : (wordProduct2 (u ++ v))⁻¹ * wordProduct2 (u ++ w) = wordProduct2 (v.reverse ++ w) := by
      rw [word_product_append3, word_product_append3, word_product_append3, word_product_reverse]
      group
    unfold weightDefect
    rw [hAppEq, weight_eq_fine_coordinates hN huv, weight_eq_fine_coordinates hN huw, weight_eq_fine_coordinates hN hvw', fine_coordinates_append, fine_coordinates_append,
      fine_coordinates_append, fine_coordinates_reverse, List.getLast?_reverse]
    ring

end ArithmeticCore.MilnorWood2.Order
