/- Reading edition
Studies automorphisms twisting each generator by powers of its color class product,
showing they preserve vertex actions and retractions, and proves by induction that twisted
retracts are unchanged or cocycle-related.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.C.CocycleWeightDefectBounds

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy.CocycleWeightDefect

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma twist_word_same_color {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.InvolutionGroup (d + 2))}
    (hφ : isColorTwist col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (wordProduct2 l) = (subsetWord (colorClass col a) ^ m)⁻¹ * wordProduct2 l * subsetWord (colorClass col a) ^ m := by
  induction l with
  | nil => simp [wordProduct2]
  | cons i l ih =>
    have hb : colorClass col i = colorClass col a := by
      unfold colorClass
      rw [hl i (by simp)]
    have hw : wordProduct2 (i :: l) = gen i * wordProduct2 l := by simp [wordProduct2]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma reflect_of_not_mem2 {e : Sym2 V} {v : V} (h : v ∉ e) : edgeSwap e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma act_twist_gen (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : isColorTwist col m φ)
    (v : V) (i : Fin (d + 2)) : walkEndpoint ε v (φ (gen i)) = edgeSwap (ε i) v := by
  rw [hφ i, square_point_mul4 hW ε, square_point_mul4 hW ε, action_pow_factorial_inv hW ε m hm, action_pow_factorial hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma retract_twist_gen_of_not_mem (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : isColorTwist col m φ)
    (v : V) (i : Fin (d + 2)) (hWitness : v ∉ ε i) : exists_conjugating ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [hWitness, ↓reduceIte, reflect_of_not_mem2 hWitness] at hg
  have h1 := lift_word_mul hW ε v (subsetWord (colorClass col i) ^ m)⁻¹ (subsetWord (colorClass col i) ^ m)
  rw [inv_mul_cancel, lift_word_one2 hW ε, action_pow_factorial_inv hW ε m hm] at h1
  rw [hφ i, lift_word_mul hW ε, lift_word_mul hW ε, square_point_mul4 hW ε, action_pow_factorial_inv hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma act_twist_word (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : isColorTwist col m φ)
    (v : V) (l : List (Fin (d + 2))) : walkEndpoint ε v (φ (wordProduct2 l)) = (walkTrace ε v l).1 := by
  induction l generalizing v with
  | nil => simp [wordProduct2, walkTrace, square_point_one4 hW ε]
  | cons i l ih =>
    have hw : wordProduct2 (i :: l) = gen i * wordProduct2 l := by simp [wordProduct2]
    rw [hw, map_mul, square_point_mul4 hW ε, act_twist_gen hW ε hm hφ, ih]
    by_cases hWitness : v ∈ ε i
    · simp [walkTrace, hWitness]
    · simp [walkTrace, hWitness, reflect_of_not_mem2 hWitness]

private lemma retract_twist_word (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.InvolutionGroup (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : isColorTwist col m φ) (v : V) (l : List (Fin (d + 2))) :
    exists_conjugating ε v (φ (wordProduct2 l)) = exists_conjugating ε v (φ (wordProduct2 (walkTrace ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), wordProduct2 (i :: l') = gen i * wordProduct2 l' := fun l' => by simp [wordProduct2]
    rw [hw, map_mul, lift_word_mul hW ε, act_twist_gen hW ε hm hφ, ih]
    by_cases hWitness : v ∈ ε i
    · simp only [walkTrace, hWitness, ↓reduceIte]
      rw [hw, map_mul, lift_word_mul hW ε, act_twist_gen hW ε hm hφ]
    · simp only [walkTrace, hWitness, ↓reduceIte]
      rw [retract_twist_gen_of_not_mem hW ε hm hφ v i hWitness, one_mul, reflect_of_not_mem2 hWitness]

private lemma normalFormWord_spec2 (hN : UniqueNormalization) (g : Order.InvolutionGroup (d + 2)) : IsReducedWord (normalFormWord g) ∧ wordProduct2 (normalFormWord g) = g :=
  Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = g) (hN _ g).exists

private lemma orientSign_of_col_ne {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : exists_power_series_correction (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [exists_power_series_correction]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma orientSign_none_left (y : Option (Fin (d + 2))) : exists_power_series_correction none y = 0 := rfl

private lemma orientSign_none_right (x : Option (Fin (d + 2))) : exists_power_series_correction x none = 0 := by
  cases x <;> rfl

private lemma wordProd_nil : wordProduct2 ([] : List (Fin (d + 2))) = 1 := by simp [wordProduct2]

private lemma wordProd_append (l₁ l₂ : List (Fin (d + 2))) : wordProduct2 (l₁ ++ l₂) = wordProduct2 l₁ * wordProduct2 l₂ := by
  simp [wordProduct2]

private lemma reduced_nil : IsReducedWord ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma normalFormWord_wordProd2 (hN : UniqueNormalization) {l : List (Fin (d + 2))} (hl : IsReducedWord l) : normalFormWord (wordProduct2 l) = l :=
  (hN _ (wordProduct2 l)).unique (normalFormWord_spec2 hN (wordProduct2 l)) ⟨hl, rfl⟩

private lemma wordProd_mem_parabolic (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → wordProduct2 l ∈ sub2 S
  | [], _ => by rw [wordProd_nil]; exact one_mem _
  | i :: l, h => by
    have : wordProduct2 (i :: l) = gen i * wordProduct2 l := by simp [wordProduct2]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (wordProd_mem_parabolic S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma walkTrace_append (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    walkTrace ε v (l₁ ++ l₂) =
      ((walkTrace ε (walkTrace ε v l₁).1 l₂).1, (walkTrace ε v l₁).2 ++ (walkTrace ε (walkTrace ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    simp only [List.cons_append, walkTrace]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma walkTrace_sublist3 (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (walkTrace ε v l).2 l
  | [], v => by simp [walkTrace]
  | i :: l, v => by
    simp only [walkTrace]
    split_ifs
    · exact (walkTrace_sublist3 ε l _).cons_cons i
    · exact (walkTrace_sublist3 ε l _).cons i

omit [Fintype V] in
private lemma walk_full_append (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (walkTrace ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (walkTrace ε v l₁).2 = l₁ ∧ (walkTrace ε (walkTrace ε v l₁).1 l₂).2 = l₂ := by
  rw [walkTrace_append] at h
  dsimp only at h
  have s₁ := (walkTrace_sublist3 ε l₁ v).length_le
  have s₂ := (walkTrace_sublist3 ε l₂ (walkTrace ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (walkTrace ε v l₁).2.length = l₁.length := by omega
  exact ⟨(walkTrace_sublist3 ε l₁ v).eq_of_length e₁,
    (walkTrace_sublist3 ε l₂ _).eq_of_length (by omega)⟩

private lemma dropWhile_head_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact dropWhile_head_false p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma cocycle_common_prefix (hB : ReducedWordWeightProperties) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : IsReducedWord (p ++ X)) (hY : IsReducedWord (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    weightDefect reducedWordWeight (wordProduct2 (p ++ X)) (wordProduct2 (p ++ Y)) = weightDefect reducedWordWeight (wordProduct2 X) (wordProduct2 Y) := by
  obtain ⟨s, x', y', rfl, rfl, hNonzero⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) hNonzero,
    F s x' y' hX.right_of_append hY.right_of_append hNonzero]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, orientSign_none_left, orientSign_none_left]
    rcases hl : p.getLast? with _ | l
    · rw [orientSign_none_left, orientSign_none_left]
    · have hColNe : col l ≠ col x := hp l hl
      have hColNeY : col l ≠ col y := by rw [← hxy]; exact hColNe
      have e : exists_power_series_correction (some l) (some x) = exists_power_series_correction (some l) (some y) := by
        rw [orientSign_of_col_ne hcol hColNe, orientSign_of_col_ne hcol hColNeY, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma cocycle_same_color_prefix (hB : ReducedWordWeightProperties) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (hAXChange : IsReducedWord (A ++ X)) (hBXChange : IsReducedWord (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (hANonempty2 : A ≠ []) (hBNonempty : B ≠ []) (hAB : A ≠ B) :
    weightDefect reducedWordWeight (wordProduct2 (A ++ X)) (wordProduct2 (B ++ Y)) = weightDefect reducedWordWeight (wordProduct2 A) (wordProduct2 B) := by
  obtain ⟨s, x', y', rfl, rfl, hNonzero⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) hANonempty2
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hB2 := hB' b (by simp)
    have G := F s [] (b :: y'') hAXChange.left_of_append hBXChange.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using hAXChange) (by simpa [List.append_assoc] using hBXChange)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx hB2)
    rw [List.append_nil] at G hAXChange ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, orientSign_none_left, orientSign_none_right]
    rcases hxh : X.head? with _ | x
    · rw [orientSign_none_left, orientSign_none_right]
    · have hxk := hX x hxh
      have e : exists_power_series_correction (some l) (some x) + exists_power_series_correction (some x) (some b) = 0 := by
        rw [orientSign_of_col_ne hcol (by omega : col l ≠ col x), orientSign_of_col_ne hcol (by omega : col x ≠ col b),
          hlk, hB2, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) hBNonempty
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] hAXChange.left_of_append hBXChange.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using hAXChange) (by simpa using hBXChange)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G hBXChange ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, orientSign_none_right]
    rcases hyh : Y.head? with _ | y
    · rw [orientSign_none_right, orientSign_none_right]
    · have hyk := hY y hyh
      have e : exists_power_series_correction (some a) (some y) = exists_power_series_correction (some l) (some y) := by
        rw [orientSign_of_col_ne hcol (by omega : col a ≠ col y), orientSign_of_col_ne hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using hAXChange)
        (by simpa [List.append_assoc] using hBXChange) (by simpa using hNonzero),
      F s (a :: x'') (b :: y'') hAXChange.left_of_append hBXChange.left_of_append (by simpa using hNonzero)]
    simp

private lemma twist_retract_induction (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hC : ReducedWordCofinalWeight) (hW : wordActionLaws) (hChain15 : OrbitWeightDichotomy)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.InvolutionGroup (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : isColorTwist col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → IsReducedWord K → (walkTrace ε v K).2 = K →
      (exists_conjugating ε v (φ (wordProduct2 K)) = wordProduct2 K ∨ weightDefect reducedWordWeight (wordProduct2 K) (exists_conjugating ε v (φ (wordProduct2 K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (normalFormWord (exists_conjugating ε v (φ (wordProduct2 K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [wordProd_nil, map_one, lift_word_one2 hW]
  | succ n ih =>
    intro K v hlen hHead hSecondEq5
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [wordProd_nil, map_one, lift_word_one2 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with hLiftEq
    set S := colorClass col a with hS
    have hListSplit : a :: K' = r ++ X := by simp [r, X]
    have hRunColor : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have hRunSubset : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, colorClass, hRunColor i hi]
    have hRNe : r ≠ [] := List.cons_ne_nil _ _
    have hHeadColorNe : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using dropWhile_head_false p K' x hx
    have hXLength : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [hListSplit] at hHead hSecondEq5 ⊢
    have hReducedLeft2 : IsReducedWord r := hHead.left_of_append
    have hReducedRight2 : IsReducedWord X := hHead.right_of_append
    obtain ⟨hLeftCase2, hRightCase2⟩ := walk_full_append ε r X v hSecondEq5
    set u₁ := (walkTrace ε v r).1 with hu₁
    have hFixGenerated : exists_conjugating ε v (wordProduct2 r) = wordProduct2 r := by
      rw [((hW d V ε v).1 r).2, hLeftCase2]
    set c := subsetWord S ^ m with hc
    have hConj : φ (wordProduct2 r) = c⁻¹ * wordProduct2 r * c := twist_word_same_color hφ a r hRunColor
    have hsplit : exists_conjugating ε v (φ (wordProduct2 (r ++ X))) = exists_conjugating ε v (c⁻¹ * wordProduct2 r * c) * exists_conjugating ε u₁ (φ (wordProduct2 X)) := by
      rw [wordProd_append, map_mul, lift_word_mul hW, act_twist_word hW ε hm hφ, hConj]
    have hr_sub : wordProduct2 r ∈ sub2 S := wordProd_mem_parabolic S r hRunSubset
    have hGen := cocycle_conj_coxeter_pow_dichotomy hC hW hChain15 ε m hm S v (wordProduct2 r) hr_sub
    rw [hFixGenerated] at hGen
    set R' := exists_conjugating ε v (c⁻¹ * wordProduct2 r * c) with hR'
    have hConjMem3 : c⁻¹ * wordProduct2 r * c ∈ sub2 S :=
      mul_mem (mul_mem (inv_mem (pow_mem (generator_product_mem_subgroup S) m)) hr_sub) (pow_mem (generator_product_mem_subgroup S) m)
    have hMemSub : R' ∈ sub2 S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S hConjMem3).1
    have hLettersMem : ∀ i ∈ normalFormWord R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S hMemSub).2
    have hLettersColor : ∀ i ∈ normalFormWord R', col i = col a := fun i hi => by
      simpa [S, colorClass] using hLettersMem i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ hXLength hReducedRight2 hRightCase2
    set Y' := exists_conjugating ε u₁ (φ (wordProduct2 X)) with hY'
    have hNormalR := normalFormWord_spec2 hN R'
    have hNormalY := normalFormWord_spec2 hN Y'
    have hGeneratedNeOne : wordProduct2 r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.InvolutionGroup (d + 2))).unique ⟨hReducedLeft2, h⟩ ⟨reduced_nil, wordProd_nil⟩
      exact hRNe this
    have hRPrimeNeOne : R' ≠ 1 := by
      rcases hGen with h | h
      · rw [h]; exact hGeneratedNeOne
      · exact (ne_one_of_weightDefect_eq_one hC _ _ h).2
    have hWordNonempty : normalFormWord R' ≠ [] := by
      intro h
      apply hRPrimeNeOne
      rw [← hNormalR.2, h, wordProd_nil]
    have hHeadColorNe2 : ∀ y ∈ (normalFormWord Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have hYOne : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, wordProd_nil]
          · rw [hXe, wordProd_nil] at h
            exact absurd rfl (ne_one_of_weightDefect_eq_one hC _ _ h).1
        rw [hYOne, show (1 : Order.InvolutionGroup (d + 2)) = wordProduct2 [] from wordProd_nil.symm, normalFormWord_wordProd2 hN reduced_nil] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact hHeadColorNe x (by rw [hXe]; rfl)
    have hAppendReduced : IsReducedWord (normalFormWord R' ++ normalFormWord Y') := by
      refine List.IsChain.append hNormalR.1 hNormalY.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact hHeadColorNe2 x hy (hLettersColor x (List.mem_of_getLast? hx))
    have hnew : exists_conjugating ε v (φ (wordProduct2 (r ++ X))) = wordProduct2 (normalFormWord R' ++ normalFormWord Y') := by
      rw [hsplit, wordProd_append, hNormalR.2, hNormalY.2]
    rw [hnew, normalFormWord_wordProd2 hN hAppendReduced]
    refine ⟨?_, ?_⟩
    · rcases hGen with h | h
      · have hEqR : normalFormWord R' = r := by rw [h, normalFormWord_wordProd2 hN hReducedLeft2]
        rw [hEqR]
        rcases IH1 with h' | h'
        · left
          rw [h', normalFormWord_wordProd2 hN hReducedRight2]
        · right
          have hXNe : X ≠ [] := by
            intro hEq
            rw [hEq, wordProd_nil] at         h'
            exact (ne_one_of_weightDefect_eq_one                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil hXNe
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [cocycle_common_prefix hB hcol                r X (normalFormWord Y') hHead (by rw [← hEqR]; exact hAppendReduced) x b
            (by rw [hXe]; rfl) hb hbx.symm,  hNormalY.2]
          · exact h'
          · intro l hl
            rw [hRunColor l (List.mem_of_getLast? hl)]
            exact fun e => hHeadColorNe x         (by rw [hXe]; rfl) e.symm
      · right
        have hNonzero : r ≠ normalFormWord R' := by
          intro e
          rw [← hNormalR.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [weightDefect, inv_mul_cancel] at h
          omega
        rw [cocycle_same_color_prefix hB hcol r (normalFormWord R') X (normalFormWord Y') (col a) hHead hAppendReduced hRunColor hLettersColor hHeadColorNe
          hHeadColorNe2 hRNe hWordNonempty hNonzero, hNormalR.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil hWordNonempty
      refine ⟨b, by rw [hb]; rfl, hLettersColor b (by rw [hb]; simp)⟩


theorem twist_retract_cocycle : chainImpliesTwistMonotonicity := by
  intro hN hB hC hW hChain15 d V _ _ ε m col φ hm hcol hφ v g
  have hK := normalFormWord_spec2 hN (exists_conjugating ε v g)
  have hSecondEq5 : (walkTrace ε v (normalFormWord (exists_conjugating ε v g))).2 = normalFormWord (exists_conjugating ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : exists_conjugating ε v (φ g) = exists_conjugating ε v (φ (wordProduct2 (normalFormWord (exists_conjugating ε v g)))) := by
    conv_lhs => rw [← (normalFormWord_spec2 hN g).2]
    rw [retract_twist_word hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (normalFormWord g)).2, (normalFormWord_spec2 hN g).2]
  have key := (twist_retract_induction hN hB hC hW hChain15 ε hm hcol hφ _ _ v le_rfl hK.1 hSecondEq5).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := ne_one_of_weightDefect_eq_one hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end ArithmeticCore.MilnorWood2.Monodromy
