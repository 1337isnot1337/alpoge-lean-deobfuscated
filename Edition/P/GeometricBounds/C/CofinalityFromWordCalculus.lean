/- Reading edition
Uses cyclic reduced words cycling through all letters, whose evaluations are powers of the
full word, together with signed adjacent sums, to prove a cofinality property for word
weights.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

private def cyclicIndex (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma cyclic_index_val (d k : ℕ) : (cyclicIndex d k).val = k % (d + 2) := rfl

private def cyclicWord (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => cyclicIndex d k

private lemma word_product_append {d : ℕ} (l l' : List (Fin d)) : wordProduct2 (l ++ l') = wordProduct2 l * wordProduct2 l' := by
  simp [wordProduct2]

private lemma gen_mul_self2 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma succ_mod_cases (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma int_sign_sub_nat (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma cyclic_word_last (d j : ℕ) : (cyclicWord d (j + 1)).getLast? = some (cyclicIndex d j) := by
  simp [cyclicWord, List.range_succ]

private lemma cyclic_word_reduced (d n : ℕ) : IsReducedWord (cyclicWord d n) := by
  induction n with
  | zero => simp [cyclicWord, IsReducedWord]
  | succ n ih =>
    have h : cyclicWord d (n + 1) = cyclicWord d n ++ [cyclicIndex d n] := by simp [cyclicWord, List.range_succ]
    rw [IsReducedWord, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [cyclicWord] at hx
    · rw [cyclic_word_last] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [cyclic_index_val, cyclic_index_val] at this
      rcases succ_mod_cases (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma cyclic_word_eval_pow (d q : ℕ) :
    wordProduct2 (cyclicWord d ((d + 2) * q)) = subsetWord (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [cyclicWord, wordProduct2]
  | succ q ih =>
    have h : cyclicWord d ((d + 2) * (q + 1)) = cyclicWord d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, cyclicWord, List.range_add, List.map_append, ← cyclicWord, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, cyclic_index_val]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, word_product_append, ih, pow_succ]
    simp [subsetWord]

private lemma cyclic_word_prefix (d j k : ℕ) (h : j < k) :
    ∃ combined_hypotheses, cyclicWord d k = cyclicWord d j ++ cyclicIndex d j :: combined_hypotheses := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => cyclicIndex d (j + (i + 1)), ?_⟩
  simp [cyclicWord, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma range_map_or_first_mismatch {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma exists_reduced_product_of_suffix_cancel {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), IsReducedWord x → IsReducedWord y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ IsReducedWord (x₁ ++ y₂) ∧
      wordProduct2 (x₁ ++ y₂) = wordProduct2 x * wordProduct2 y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [wordProduct2]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : IsReducedWord y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : IsReducedWord x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, word_product_append, show a :: y = [a] ++ y from rfl, word_product_append]
      simp only [wordProduct2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), gen_mul_self2, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [word_product_append]⟩
      rw [IsReducedWord, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v hHead hHead2
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hHead
      subst hHead hHead2
      exact hl hu

private lemma sign_defect_eq_one {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ cyclicIndex d j)
    (hr : ∀ a, (cyclicWord d j).getLast? = some a → e ≠ a) :
    exists_power_series_correction (cyclicWord d j).getLast? (some (cyclicIndex d j)) + exists_power_series_correction (some (cyclicIndex d j)) (some e) -
      exists_power_series_correction (cyclicWord d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, cyclic_index_val]))
    simp only [cyclicWord, List.range_zero, List.map_nil, List.getLast?_nil, exists_power_series_correction, cyclic_index_val, Nat.zero_mod, int_sign_sub_nat]
    split_ifs <;> omega
  · rw [cyclic_word_last]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (cyclic_word_last d i) (Fin.ext (by simp [h, cyclic_index_val]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, cyclic_index_val]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [exists_power_series_correction, cyclic_index_val, int_sign_sub_nat]
    rcases succ_mod_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma sign_defect_terminal_eq_one {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    exists_power_series_correction (cyclicWord d k).getLast? (some (cyclicIndex d k)) + exists_power_series_correction (some (cyclicIndex d k)) none -
      exists_power_series_correction (cyclicWord d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [cyclic_word_last]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [exists_power_series_correction, cyclic_index_val, int_sign_sub_nat]
  rcases succ_mod_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem cofinality_from_word_calculus : CofinalityFromWordCalculus := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, hBoundD⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, hYSpec, hw⟩ := exists_reduced_product_of_suffix_cancel p (cyclicWord d ((d + 2) * n)) (cyclic_word_reduced d _) hp
  rw [← cyclic_word_eval_pow, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [cyclicWord] at this
    omega
  have hk : x₁ = cyclicWord d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [cyclicWord, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases range_map_or_first_mismatch (fun k => cyclicIndex d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, hLen2⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = cyclicWord d m.length at hA
    rw [hLen2] at hA
    subst hA
    have hLen : (cyclicWord d k).length = k := by simp [cyclicWord]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [cyclic_word_eval_pow]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨combined_hypotheses, hSplit24⟩ := cyclic_word_prefix d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = cyclicWord d k ++ cyclicIndex d k :: (combined_hypotheses ++ y₂) := by
        rw [hk, hSplit24]; simp
      have hChain := hBoundD (cyclicWord d k) (cyclicIndex d k :: (combined_hypotheses ++ y₂)) [] (hsplit ▸ hYSpec) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at hChain
      rw [hsplit, hChain]
      exact sign_defect_terminal_eq_one _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = cyclicWord d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [cyclicWord] at this
      omega
    obtain ⟨combined_hypotheses, hSplit24⟩ := cyclic_word_prefix d j x₁.length hj
    have hsplit : x₁ ++ y₂ = cyclicWord d j ++ cyclicIndex d j :: (combined_hypotheses ++ y₂) := by
      rw [hk, hSplit24]; simp
    have hr : ∀ a, (cyclicWord d j).getLast? = some a → e ≠ a := by
      intro a ha hNotRel
      have := (List.isChain_append.1 (hm' ▸ hm : IsReducedWord (cyclicWord d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this hNotRel.symm
    rw [hsplit, hm', hBoundD _ _ _ (hsplit ▸ hYSpec) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact sign_defect_eq_one j e he hr

end ArithmeticCore.MilnorWood2.Order
