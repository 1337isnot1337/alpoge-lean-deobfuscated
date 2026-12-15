/- Reading edition
Combines orientation sign identities and properties of consecutive finite indices with
word calculus hypotheses to establish the cofinal weight criterion.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private lemma orientSign_some_some (a b : Fin d) :
    exists_power_series_correction (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [exists_power_series_correction]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma pair_weight_none_left (y : Option (Fin d)) : exists_power_series_correction none y = 0 := rfl

private lemma pair_weight_none_right (x : Option (Fin d)) : exists_power_series_correction x none = 0 := by
  cases x <;> rfl

private lemma orientSign_defect_eq_one_or_neg_one (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (hNotBothNone : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    exists_power_series_correction x y + exists_power_series_correction y z - exists_power_series_correction x z = 1 ∨ exists_power_series_correction x y + exists_power_series_correction y z - exists_power_series_correction x z = -1 := by
  have hCastNe6 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at hNotBothNone
  · simp at hx
  · simp at hx
  · have := hCastNe6 a b (hyz a rfl b rfl)
    simp only [pair_weight_none_left, orientSign_some_some]
    split_ifs <;> omega
  · simp at hNotBothNone
  · have := hCastNe6 c b (hxz c rfl b rfl)
    simp only [pair_weight_none_left, pair_weight_none_right, orientSign_some_some]
    split_ifs <;> omega
  · have := hCastNe6 c a (hxy c rfl a rfl)
    simp only [pair_weight_none_right, orientSign_some_some]
    split_ifs <;> omega
  · have := hCastNe6 a b (hyz a rfl b rfl)
    have := hCastNe6 c b (hxz c rfl b rfl)
    have := hCastNe6 c a (hxy c rfl a rfl)
    simp only [orientSign_some_some]
    split_ifs <;> omega

private lemma orientSign_defect_of_successor (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    exists_power_series_correction x (some a) + exists_power_series_correction (some a) z - exists_power_series_correction x z = 1 := by
  have hCastNe6 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := hCastNe6 b a fun h => hza (h ▸ rfl)
    simp only [pair_weight_none_left, orientSign_some_some]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [pair_weight_none_right, orientSign_some_some]
    split_ifs <;> omega
  · have := hxa c rfl
    have := hCastNe6 b a fun h => hza (h ▸ rfl)
    have := hCastNe6 c b (hxz c rfl b rfl)
    simp only [orientSign_some_some]
    split_ifs <;> omega

private lemma eval_word_nil : wordProduct2 ([] : List (Fin d)) = 1 := by
  simp [wordProduct2]

private lemma last_ne_head_of_reduced_append {u v : List (Fin d)} (h : IsReducedWord (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma finRange_isChain_succ (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma finRange_reduced (n : ℕ) : IsReducedWord (List.finRange n) :=
  (finRange_isChain_succ n).imp fun a b h hab => by subst hab; omega

private lemma orderedProduct_univ_eq_finRange (n : ℕ) : subsetWord (d := n) Finset.univ = wordProduct2 (List.finRange n) := by
  simp [subsetWord]

private lemma finRange_getLast (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma finRange_head (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem cofinal_weight_from_word_calculus : CofinalWeightFromWordCalculus := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, hBPart⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [hBPart u v w hl hl' hvw]
    refine orientSign_defect_eq_one_or_neg_one _ _ _ (last_ne_head_of_reduced_append hl)
      (last_ne_head_of_reduced_append hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases hWitness : v = []
      · subst hWitness
        exact hg (by simp [eval_word_nil])
      · exact hh (by simp [hcon hWitness, eval_word_nil])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [orderedProduct_univ_eq_finRange] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have hDegB := finRange_reduced (d + 2)
    rw [huv] at hDegB hgd ⊢
    rw [hBPart u v w hDegB hl hvw]
    have hsucc := finRange_isChain_succ (d + 2)
    rw [huv] at hsucc
    have hChain := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, finRange_getLast]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := last_ne_head_of_reduced_append hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, pair_weight_none_left, pair_weight_none_right, orientSign_some_some,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine orientSign_defect_of_successor _ _ a (fun c hc => hChain c hc a rfl) ?_ (hvw a rfl)
        (last_ne_head_of_reduced_append hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := finRange_head (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [eval_word_nil])

end ArithmeticCore.MilnorWood2.Order
