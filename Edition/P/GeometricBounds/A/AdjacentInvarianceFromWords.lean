/- Reading edition
Shows adjacent braid automorphisms preserve the signed adjacent-letter sum of reduced
words, by analyzing maximal blocks of the two swapped letters and rewriting them
inductively.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private lemma gen_mul_self (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma gen_mul_gen_mul_cancel (x : Fin d) (g : InvolutionGroup d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private lemma eval_word_nil : wordProduct2 ([] : List (Fin d)) = 1 := by simp [wordProduct2]

private lemma word_product_cons3 (x : Fin d) (l : List (Fin d)) : wordProduct2 (x :: l) = gen x * wordProduct2 l := by
  simp [wordProduct2]

private lemma word_product_append4 (l m : List (Fin d)) : wordProduct2 (l ++ m) = wordProduct2 l * wordProduct2 m := by
  simp [wordProduct2]

private lemma fine_coordinates_cons (x : Fin d) (l : List (Fin d)) :
    wordWeight (x :: l) = exists_power_series_correction (some x) l.head? + wordWeight l := by
  cases l <;> rfl

private lemma sign_term_some (x y : Fin d) : exists_power_series_correction (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma sign_term_right_congr {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    exists_power_series_correction (some x) (some y) = exists_power_series_correction (some x) (some z) := by
  have hNeA : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have hXNeB : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [sign_term_some] <;>
    split_ifs <;> omega

private lemma sign_term_left_congr {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    exists_power_series_correction (some y) (some x) = exists_power_series_correction (some z) (some x) := by
  have hNeA : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have hXNeB : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [sign_term_some] <;>
    split_ifs <;> omega

private lemma sign_term_trans_pair {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    exists_power_series_correction (some x) (some y) + exists_power_series_correction (some y) (some z) = exists_power_series_correction (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [sign_term_some] <;> split_ifs <;> omega

private lemma eq_of_two_values {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma fine_coordinates_alternating {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), IsReducedWord (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      wordWeight (x :: B) = exists_power_series_correction (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [wordWeight, sign_term_some]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := fine_coordinates_alternating hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show wordWeight (x :: y :: B) = exists_power_series_correction (some x) (some y) + wordWeight (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact sign_term_trans_pair hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma braid_gen_pair {a b : Fin d} {φ : MulAut (InvolutionGroup d)} (hφ : IsAdjacentSwapLift a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, gen_mul_self, mul_one]
  · rw [hφ.2.2.1]

private lemma conj_pair_gen {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, gen_mul_self, gen_mul_gen_mul_cancel, mul_one]

private lemma braid_alternating_word {a b : Fin d} {φ : MulAut (InvolutionGroup d)} (hφ : IsAdjacentSwapLift a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), IsReducedWord (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (wordProduct2 (x :: B)) = gen b * gen a * wordProduct2 (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (wordProduct2 (x :: B)) = wordProduct2 (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [word_product_cons3, eval_word_nil, mul_one]
    exact braid_gen_pair hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := braid_alternating_word hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have hMemIcc := hx y (by simp)
    have hMemLast := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [word_product_cons3, map_mul, ih.2 hzy, braid_gen_pair hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := eq_of_two_values hxab hMemIcc hMemLast hzx hr'.1
      rw [word_product_cons3, map_mul, ih.1 hzy, braid_gen_pair hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * wordProduct2 (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * wordProduct2 (y :: B) := by simp only [mul_assoc]
        _ = gen x * wordProduct2 (y :: B) := by rw [conj_pair_gen x hxab]

private lemma braid_alternating_block {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (InvolutionGroup d)}
    (hφ : IsAdjacentSwapLift a b φ) (x : Fin d) (B : List (Fin d)) (hr : IsReducedWord (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, IsReducedWord (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ wordProduct2 (c :: C) = φ (wordProduct2 (x :: B)) ∧
      wordWeight (c :: C) = wordWeight (x :: B) := by
  have hNe : a ≠ b := fun h => by rw [h] at hab; omega
  have hPhiAux := braid_alternating_word hφ B x hr hx
  have hAbAux := fine_coordinates_alternating hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [word_product_cons3, word_product_cons3, eval_word_nil, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) hNe.symm
        · have hChain := List.isChain_cons_cons.mp hr'.2
          have hEndpoints : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases hEndpoints w (by simp) with h | h
            · exact h
            · exact absurd h.symm hChain.1
          refine ⟨w, D, hChain.2, hEndpoints, ?_, ?_⟩
          · rw [hPhiAux.1 hzx]
            simp only [word_product_cons3, mul_assoc, gen_mul_gen_mul_cancel]
          · rw [fine_coordinates_alternating hab D w hChain.2 hEndpoints, hAbAux, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hNe.symm, List.isChain_cons_cons.mpr ⟨hNe, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [hPhiAux.1 hzx, word_product_cons3, word_product_cons3, mul_assoc]
      · have hB' : IsReducedWord (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨hNe.symm, List.isChain_cons_cons.mpr ⟨hNe, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [fine_coordinates_alternating hab (a :: x :: B) x hB' hab', hAbAux, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (hPhiAux.2 hzx).symm, rfl⟩

private lemma split_pair_prefix (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := split_pair_prefix a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma braid_preserves_fine_coordinates (hB : ReducedWordWeightProperties) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (InvolutionGroup d)} (hφ : IsAdjacentSwapLift a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → IsReducedWord l → ∃ l', IsReducedWord l' ∧ wordProduct2 l' = φ (wordProduct2 l) ∧
      wordWeight l' = wordWeight l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [eval_word_nil], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl hLen
    obtain ⟨B, m, rfl, hChain9, hm⟩ := split_pair_prefix a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [eval_word_nil], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have hChain19 : IsReducedWord (x :: m) := hLen
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, hOut⟩ := ih m hlen (List.isChain_cons.mp hChain19).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases hHead3 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp hHead3)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', hWitness27⟩ := hOut w hHead3 hw
              rw [hy'] at hy
              have hYEq : y' = y := Option.some.inj hy
              rw [← hYEq]
              rintro rfl
              rcases hWitness27 with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w hHead3 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp hChain19).1 w hHead3
        have hHeadEq : exists_power_series_correction (some x) m'.head? = exists_power_series_correction (some x) m.head? := by
          rcases hHead3 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp hHead3)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', hWitness27⟩ := hOut w hHead3 hw
              rw [hy']
              exact sign_term_right_congr hab hx.1 hx.2 hWitness27 hw
            · push Not at hw
              rw [hout w hHead3 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, word_product_cons3, word_product_cons3, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [fine_coordinates_cons, fine_coordinates_cons, hHeadEq, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy hMemIcc
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd hMemIcc (by push Not; exact hx)
    · have hChain19 := List.isChain_append.mp hLen
      obtain ⟨hFirst, hrm, -⟩ := hChain19
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases hHead3 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp hHead3)]
          rfl
        · have hw := hm w hHead3
          push Not at hw
          exact hout w hHead3 hw.1 hw.2
      obtain ⟨c, C, hC, hStep40, hBraid, hBraidTail⟩ := braid_alternating_block hab hφ x B hFirst hChain9
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          exists_power_series_correction (some p) m.head? = exists_power_series_correction (some q) m.head? := by
        intro p q hp hq
        rcases hHead3 : m.head? with _ | w
        · rfl
        · have hw := hm w hHead3
          push Not at hw
          exact sign_term_left_congr hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨hC, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := hStep40 p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [word_product_append4, word_product_append4, map_mul, hBraid, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, hBraidTail, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (hStep40 _ (List.getLast_mem _)) (hChain9 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases hChain9 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, hStep40 c (by simp)⟩

theorem adjacent_invariance_from_words : AdjacentInvarianceFromWords := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := braid_preserves_fine_coordinates hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end ArithmeticCore.MilnorWood2.Order
