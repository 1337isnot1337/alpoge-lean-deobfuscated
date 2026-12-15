/- Reading edition
Decomposes cocycle normal forms into blocks around an adjacent generator pair and tracks
the integer word-weight difference by induction to prove the adjacent-twist coboundary
theorem.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.M.MonodromyActionBasics

noncomputable section

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order Equiv MonodromyBasics

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def blockWord (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) (w : V) (t : Order.InvolutionGroup (d + 2)) :
    List (Fin (d + 2)) :=
  normalFormWord (exists_conjugating E w (ψ t))

private def stackWord (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) :
    List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => stackWord E ψ s ++ blockWord E ψ w t ++ [x]

private def stackVertices (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = edgeSwap (ε x) (walkEndpoint ε w₀ t₀) ∧ stackVertices ε v w₀ s

private def PairBlockInvariant (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.InvolutionGroup (d + 2))
    (s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))) (w : V) (t : Order.InvolutionGroup (d + 2)) : Prop :=
  t ∈ sub2 {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ sub2 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ stackVertices ε v w s ∧
    walkEndpoint ε v g = walkEndpoint ε w t

private def hasBlockDecomp (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) (v : V) (g : Order.InvolutionGroup (d + 2))
    (s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))) (w : V) (t : Order.InvolutionGroup (d + 2)) : Prop :=
  exists_conjugating E v (ψ g) = wordProduct2 (stackWord E ψ s ++ blockWord E ψ w t) ∧ IsReducedWord (stackWord E ψ s ++ blockWord E ψ w t)

private def abPotentialSum (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (edgeSwap (ε i) v) - u v else 0) + abPotentialSum a b ε u (edgeSwap (ε i) v) l

private def pairTwistCompat (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) : Prop :=
  (∀ w g, walkEndpoint E w (ψ g) = walkEndpoint ε w g) ∧ (∀ t ∈ sub2 {a, b}, ψ t ∈ sub2 {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ sub2 {a, b}, (exists_conjugating E w (ψ t) = 1 ↔ exists_conjugating ε w t = 1)

private def optNotAB (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def optABEquiv (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ optNotAB a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma pairTwistCompat_one (ε : Fin (d + 2) → Sym2 V) : pairTwistCompat a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma stackWord_getLast_eq (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2)))
    (s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))) : (stackWord E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [stackWord]

omit [Fintype V] in
private lemma stackWord_eq_nil_iff (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2)))
    (s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))) : stackWord E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [stackWord]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [stackWord]

omit [Fintype V] in
private lemma evalWord_blockWord (hN : UniqueNormalization) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) (w : V)
    (t : Order.InvolutionGroup (d + 2)) : wordProduct2 (blockWord E ψ w t) = exists_conjugating E w (ψ t) :=
  (normal_form_spec hN _).2

private lemma mem_blockWord_ab (hw : wordActionLaws) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.InvolutionGroup (d + 2))}
    (hc : pairTwistCompat a b ε E ψ) {w : V} {t : Order.InvolutionGroup (d + 2)} (ht : t ∈ sub2 {a, b}) :
    ∀ x ∈ blockWord E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (cocycle_mem_closure hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma blockWord_eq_nil_iff (hN : UniqueNormalization) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.InvolutionGroup (d + 2))}
    (hc : pairTwistCompat a b ε E ψ) {w : V} {t : Order.InvolutionGroup (d + 2)} (ht : t ∈ sub2 {a, b}) :
    blockWord E ψ w t = [] ↔ exists_conjugating ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← evalWord_blockWord hN E ψ w t, h]
    simp [wordProduct2]
  · intro h
    simp only [blockWord, h, normalForm_one hN]

private lemma gen_mem_sub_pair {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ sub2 ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma stackWord_getLast_ne_ab {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.InvolutionGroup (d + 2))}
    {s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ sub2 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (stackWord E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [stackWord_getLast_eq] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma reduced_of_append_left {P R : List (Fin (d + 2))} (h : IsReducedWord (P ++ R)) : IsReducedWord P :=
  (List.isChain_append.mp h).1

private lemma reduced_append_ab {P R : List (Fin (d + 2))} (hP : IsReducedWord P)
    (hLastNe2 : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : IsReducedWord R) (hMemCases : ∀ y ∈ R, y = a ∨ y = b) : IsReducedWord (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := hLastNe2 x hx
  have h2 := hMemCases y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section Section3
variable (hN : UniqueNormalization) (hw : wordActionLaws) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.InvolutionGroup (d + 2))}
  (hc : pairTwistCompat a b ε E ψ) {v : V} {g : Order.InvolutionGroup (d + 2)} {s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.InvolutionGroup (d + 2)} (hB : PairBlockInvariant a b ε v g s w t) (hG : hasBlockDecomp E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma hasBlockDecomp_mul_ab (hi : i = a ∨ i = b) : hasBlockDecomp E ψ v (g * gen i) s w (t * gen i) := by
  have hd : walkEndpoint E v (ψ g) = walkEndpoint E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ sub2 {a, b} := mul_mem hB.1 (gen_mem_sub_pair hi)
  refine ⟨?_, ?_⟩
  · rw [word_product_append5, evalWord_blockWord hN, map_mul, map_mul, liftWord_mul hw, liftWord_mul hw, hG.1, word_product_append5, evalWord_blockWord hN, hd,
      mul_assoc]
  · exact reduced_append_ab (reduced_of_append_left hG.2) (stackWord_getLast_ne_ab hB.2.1) (normal_form_spec hN _).1 (mem_blockWord_ab hw hc ht')

omit hN in
private lemma hasBlockDecomp_mul_not_mem (hia : i ≠ a) (hib : i ≠ b) (hy : walkEndpoint ε w t ∉ ε i) : hasBlockDecomp E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, liftWord_mul hw, hψ.1, lift_word_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma hasBlockDecomp_mul_push (hia : i ≠ a) (hib : i ≠ b) (hy : walkEndpoint ε w t ∈ ε i)
    (hn : ¬(exists_conjugating ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    hasBlockDecomp E ψ v (g * gen i) ((w, t, i) :: s) (edgeSwap (ε i) (walkEndpoint ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have hListNil : blockWord E ψ (edgeSwap (ε i) (walkEndpoint ε w t)) 1 = [] := by
    simp only [blockWord, map_one, lift_word_one hw, normalForm_one hN]
  have hL : stackWord E ψ ((w, t, i) :: s) ++ blockWord E ψ (edgeSwap (ε i) (walkEndpoint ε w t)) 1 =
      (stackWord E ψ s ++ blockWord E ψ w t) ++ [i] := by
    rw [hListNil, List.append_nil]
    rfl
  unfold hasBlockDecomp
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, liftWord_mul hw, hψ.1, lift_word_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, word_product_append5 (_ ++ _)]
    simp [wordProduct2]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : blockWord E ψ w t = []
    · have h1 : exists_conjugating ε w t = 1 := (blockWord_eq_nil_iff hN hc hB.1).mp hr
      rw [hr, List.append_nil, stackWord_getLast_eq] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases mem_blockWord_ab hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma hasBlockDecomp_mul_pop (hia : i ≠ a) (hib : i ≠ b) (hy : walkEndpoint ε w t ∈ ε i) (h1 : exists_conjugating ε w t = 1) {w₀ : V}
    {t₀ : Order.InvolutionGroup (d + 2)} {s₀ : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    hasBlockDecomp E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : blockWord E ψ w t = [] := (blockWord_eq_nil_iff hN hc hB.1).mpr h1
  have hFirst22 := hG.1
  have hSecond18 := hG.2
  simp only [stackWord, hr, List.append_nil] at hFirst22 hSecond18
  refine ⟨?_, reduced_of_append_left hSecond18⟩
  rw [map_mul, liftWord_mul hw, hψ.1, lift_word_gen hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hFirst22, word_product_append5 (_ ++ _)]
  simp [wordProduct2, mul_assoc, gen_mul_self]

end Section3

section ListResults
variable (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.InvolutionGroup (d + 2)}
  {s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))} {w : V} {t : Order.InvolutionGroup (d + 2)} (hB : PairBlockInvariant a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma splitData_mul_ab (hi : i = a ∨ i = b) : PairBlockInvariant a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (gen_mem_sub_pair hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [square_point_mul hw, square_point_mul hw, hB.2.2.2]

private lemma splitData_mul_not_mem (hy : walkEndpoint ε w t ∉ ε i) : PairBlockInvariant a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [square_point_mul hw, square_point_gen hw, hB.2.2.2, reflect_eq_self_of_not_mem hy]

private lemma splitData_mul_push (hia : i ≠ a) (hib : i ≠ b) :
    PairBlockInvariant a b ε v (g * gen i) ((w, t, i) :: s) (edgeSwap (ε i) (walkEndpoint ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [square_point_mul hw, square_point_gen hw, hB.2.2.2, square_point_one hw]

private lemma splitData_mul_pop (h1 : exists_conjugating ε w t = 1) {w₀ : V} {t₀ : Order.InvolutionGroup (d + 2)}
    {s₀ : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    PairBlockInvariant a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e heMem => hB.2.1 e (List.mem_cons_of_mem _ heMem), hch, ?_⟩
  rw [square_point_mul hw, square_point_gen hw, hB.2.2.2, action_eq_of_cocycle_eq_one hw ε h1, hw0, MonodromyBasics.reflect_reflect2]

end ListResults

private lemma int_sign_eq_of_same_sign {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma stepWeight_congr_left (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : optABEquiv a b o o')
    (hr : optNotAB a b r) : exists_power_series_correction o r = exists_power_series_correction o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have hNeA : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have hNeB : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply int_sign_eq_of_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma stepWeight_congr_right (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : optNotAB a b o)
    (h : optABEquiv a b r r') : exists_power_series_correction o r = exists_power_series_correction o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have hNeA : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have hNeB : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply int_sign_eq_of_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma wordWeight_append_singleton (hSmallCover : ReducedWordWeightProperties) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    wordWeight (L ++ [i]) = wordWeight L + exists_power_series_correction L.getLast? (some i) := by
  rw [(hSmallCover (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show wordWeight [i] = 0 from rfl, add_zero]

private lemma blockWord_head_abEquiv (hN : UniqueNormalization) (hw : wordActionLaws) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.InvolutionGroup (d + 2))} (hc : pairTwistCompat a b ε E ψ) {w : V} {t : Order.InvolutionGroup (d + 2)}
    (ht : t ∈ sub2 {a, b}) : optABEquiv a b (blockWord ε 1 w t).head? (blockWord E ψ w t).head? := by
  by_cases h : exists_conjugating ε w t = 1
  · rw [(blockWord_eq_nil_iff hN (pairTwistCompat_one ε) ht).mpr h, (blockWord_eq_nil_iff hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : blockWord ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((blockWord_eq_nil_iff hN (pairTwistCompat_one ε) ht).mp hr) h
    rcases hr' : blockWord E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((blockWord_eq_nil_iff hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, mem_blockWord_ab hw (pairTwistCompat_one ε) ht p (by rw [hr]; simp),
      mem_blockWord_ab hw hc ht q (by rw [hr']; simp)⟩

private lemma decompWord_getLast_abEquiv (hN : UniqueNormalization) (hw : wordActionLaws) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.InvolutionGroup (d + 2))} (hc : pairTwistCompat a b ε E ψ) {v : V} {g : Order.InvolutionGroup (d + 2)}
    {s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))} {w : V} {t : Order.InvolutionGroup (d + 2)} (hB : PairBlockInvariant a b ε v g s w t) :
    optABEquiv a b (stackWord ε 1 s ++ blockWord ε 1 w t).getLast? (stackWord E ψ s ++ blockWord E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : exists_conjugating ε w t = 1
  · rw [(blockWord_eq_nil_iff hN (pairTwistCompat_one ε) ht).mpr h, (blockWord_eq_nil_iff hN hc ht).mpr h, List.append_nil,
      List.append_nil, stackWord_getLast_eq, stackWord_getLast_eq]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : blockWord ε 1 w t ≠ [] := fun h' => h ((blockWord_eq_nil_iff hN (pairTwistCompat_one ε) ht).mp h')
    have h2 : blockWord E ψ w t ≠ [] := fun h' => h ((blockWord_eq_nil_iff hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, mem_blockWord_ab hw (pairTwistCompat_one ε) ht _ (List.getLast_mem h1),
      mem_blockWord_ab hw hc ht _ (List.getLast_mem h2)⟩

private lemma abPotentialSum_append (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    abPotentialSum a b ε u v (l ++ m) = abPotentialSum a b ε u v l + abPotentialSum a b ε u (walkEndpoint ε v (wordProduct2 l)) m := by
  induction l generalizing v with
  | nil => simp [abPotentialSum, wordProduct2, square_point_one hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [abPotentialSum]
    rw [ih, word_product_cons4, square_point_mul hw, square_point_gen hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.InvolutionGroup (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma wordWeight_diff_append_singleton (hSmallCover : ReducedWordWeightProperties) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : optABEquiv a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    wordWeight (L' ++ [i]) - wordWeight (L ++ [i]) = wordWeight L' - wordWeight L := by
  rw [wordWeight_append_singleton hSmallCover, wordWeight_append_singleton hSmallCover,
    stepWeight_congr_left hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma wordWeight_diff_mul_ab (hN : UniqueNormalization) (hw : wordActionLaws) (hSmallCover : ReducedWordWeightProperties) (hab : (b : ℕ) = a + 1)
    (hc : pairTwistCompat a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ sub2 {a, b}, reducedWordWeight (exists_conjugating ε' w (φ t)) = reducedWordWeight (exists_conjugating ε w t) + u (walkEndpoint ε w t) - u w)
    {v : V} {g : Order.InvolutionGroup (d + 2)} {s : List (V × Order.InvolutionGroup (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.InvolutionGroup (d + 2)} (hB : PairBlockInvariant a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    wordWeight (stackWord ε' φ s ++ blockWord ε' φ w (t * gen i)) - wordWeight (stackWord ε 1 s ++ blockWord ε 1 w (t * gen i)) =
      wordWeight (stackWord ε' φ s ++ blockWord ε' φ w t) - wordWeight (stackWord ε 1 s ++ blockWord ε 1 w t) +
        (u (edgeSwap (ε i) (walkEndpoint ε w t)) - u (walkEndpoint ε w t)) := by
  have hout : optNotAB a b (stackWord ε 1 s).getLast? := by
    rw [stackWord_getLast_eq]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ sub2 {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (stackWord ε' φ s).getLast? = (stackWord ε 1 s).getLast? := by rw [stackWord_getLast_eq, stackWord_getLast_eq]
  have hWeightOne : ∀ t', wordWeight (blockWord ε 1 w t') = reducedWordWeight (exists_conjugating ε w t') := fun t' => rfl
  have hWeightPhi : ∀ t', wordWeight (blockWord ε' φ w t') = reducedWordWeight (exists_conjugating ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) (t' : Order.InvolutionGroup (d + 2)),
      wordWeight (stackWord E ψ s ++ blockWord E ψ w t') = wordWeight (stackWord E ψ s) + exists_power_series_correction (stackWord E ψ s).getLast? (blockWord E ψ w t').head? +
        wordWeight (blockWord E ψ w t') := fun E ψ t' => (hSmallCover (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← stepWeight_congr_right hab hout (blockWord_head_abEquiv hN hw hc hti), ← stepWeight_congr_right hab hout (blockWord_head_abEquiv hN hw hc hB.1),
    hWeightOne, hWeightOne, hWeightPhi, hWeightPhi, hu w _ hti, hu w _ hB.1, square_point_mul hw, square_point_gen hw]
  ring

private lemma fineCoordinates_diff_eq_potential (hN : UniqueNormalization) (hw : wordActionLaws) (hSmallCover : ReducedWordWeightProperties) (hab : (b : ℕ) = a + 1)
    (hc : pairTwistCompat a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ sub2 {a, b}, reducedWordWeight (exists_conjugating ε' w (φ t)) = reducedWordWeight (exists_conjugating ε w t) + u (walkEndpoint ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, PairBlockInvariant a b ε v (wordProduct2 l) s w t ∧ hasBlockDecomp ε 1 v (wordProduct2 l) s w t ∧
      hasBlockDecomp ε' φ v (wordProduct2 l) s w t ∧
      wordWeight (stackWord ε' φ s ++ blockWord ε' φ w t) - wordWeight (stackWord ε 1 s ++ blockWord ε 1 w t) = abPotentialSum a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))), blockWord E ψ v 1 = [] := by
      intro E ψ
      simp [blockWord, lift_word_one hw, normalForm_one hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [wordProduct2]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [stackWord, hr, wordProduct2, lift_word_one hw]
    · simp [stackWord, hr, IsReducedWord]
    · simp [stackWord, hr, wordProduct2, lift_word_one hw]
    · simp [stackWord, hr, IsReducedWord]
    · simp [stackWord, hr, abPotentialSum, wordWeight]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, hFirst22, hSecond18, hT⟩ := ih
    have hGenAppend : wordProduct2 (l ++ [i]) = wordProduct2 l * gen i := by rw [word_product_append5]; simp [wordProduct2]
    have hTermAppend : abPotentialSum a b ε u v (l ++ [i]) = abPotentialSum a b ε u v l +
        (if i = a ∨ i = b then u (edgeSwap (ε i) (walkEndpoint ε w t)) - u (walkEndpoint ε w t) else 0) := by
      rw [abPotentialSum_append hw, hB.2.2.2]
      simp [abPotentialSum]
    rw [hGenAppend, hTermAppend]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, splitData_mul_ab hw hB hi, hasBlockDecomp_mul_ab hN hw (pairTwistCompat_one ε) hB hFirst22 hi,
        hasBlockDecomp_mul_ab hN hw hc hB hSecond18 hi, ?_⟩
      rw [wordWeight_diff_mul_ab hN hw hSmallCover hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : walkEndpoint ε w t ∈ ε i
    · by_cases hp : exists_conjugating ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := splitData_mul_pop hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', hasBlockDecomp_mul_pop hN hw (pairTwistCompat_one ε) hB hFirst22 hia hib hy h1 rfl,
            hasBlockDecomp_mul_pop hN hw hc hB hSecond18 hia hib hy h1 rfl, ?_⟩
          rw [← hT, stackWord, stackWord, (blockWord_eq_nil_iff hN (pairTwistCompat_one ε) hB.1).2 h1, (blockWord_eq_nil_iff hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, wordWeight_diff_append_singleton hSmallCover hab (decompWord_getLast_abEquiv hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, edgeSwap (ε i) (walkEndpoint ε w t), 1, splitData_mul_push hw hB hia hib,
          hasBlockDecomp_mul_push hN hw (pairTwistCompat_one ε) hB hFirst22 hia hib hy hp, hasBlockDecomp_mul_push hN hw hc hB hSecond18 hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))) (w' : V), blockWord E ψ w' 1 = [] := by
          intro E ψ w'
          simp [blockWord, lift_word_one hw, normalForm_one hN]
        rw [← hT, stackWord, stackWord, hr, hr, List.append_nil, List.append_nil,
          wordWeight_diff_append_singleton hSmallCover hab (decompWord_getLast_abEquiv hN hw hc hB) hia hib]
    · exact ⟨s, w, t, splitData_mul_not_mem hw hB hy, hasBlockDecomp_mul_not_mem hw (pairTwistCompat_one ε) hB hFirst22 hia hib hy,
        hasBlockDecomp_mul_not_mem hw hc hB hSecond18 hia hib hy, hT⟩

end Main

theorem twist_weight_coboundary : pairChangeImpliesSwapCompatibility := by
  intro hN hSmallCover hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have hKey := action_hurwitz_invariant hN hw hφ hb ha ho
  have hle : sub2 {a, b} ≤ (sub2 {a, b}).comap φ.toMonoidHom := by
    rw [sub2, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ sub2 {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ sub2 {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : pairTwistCompat a b ε ε' φ :=
    ⟨hKey, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have hWeightShift : ∀ w, ∀ t ∈ sub2 {a, b}, reducedWordWeight (exists_conjugating ε' w (φ t)) = reducedWordWeight (exists_conjugating ε w t) + u (walkEndpoint ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, reducedWordWeight (exists_conjugating ε' v (φ (wordProduct2 l))) - reducedWordWeight (exists_conjugating ε v (wordProduct2 l)) = abPotentialSum a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, hFirst22, hSecond18, hT⟩ := fineCoordinates_diff_eq_potential hN hw hSmallCover hab hc u hWeightShift v l
    have h1 := hFirst22.1
    simp only [MulAut.one_apply] at h1
    rw [hSecond18.1, h1, reduced_word_weight_of_reduced hN hSecond18.2, reduced_word_weight_of_reduced hN hFirst22.2, hT]
  have hDzIff : ∀ v g, (exists_conjugating ε' v (φ g) = 1 ↔ exists_conjugating ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, hFirst22, hSecond18, -⟩ := fineCoordinates_diff_eq_potential hN hw hSmallCover hab hc u hWeightShift v (normalFormWord g)
    rw [(normal_form_spec hN g).2] at hB hFirst22 hSecond18
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.InvolutionGroup (d + 2))), pairTwistCompat a b ε E ψ →
        hasBlockDecomp E ψ v g s w t → (exists_conjugating E v (ψ g) = 1 ↔ s = [] ∧ exists_conjugating ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← stackWord_eq_nil_iff E ψ s, ← blockWord_eq_nil_iff hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨eq_nil_of_eval_eq_one hN hG.2, fun h => by rw [h]; simp [wordProduct2]⟩
    have hKeyOne := key ε 1 (pairTwistCompat_one ε) hFirst22
    simp only [MulAut.one_apply] at hKeyOne
    rw [key ε' φ hc hSecond18, hKeyOne]
  refine ⟨?_, fun v g => ⟨hKey v g, hDzIff v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : exists_conjugating ε v h = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) (g⁻¹ * h) := by
      rw [← liftWord_mul hw, mul_inv_cancel_left]
    have e2 : exists_conjugating ε' v (φ h) = exists_conjugating ε' v (φ g) * exists_conjugating ε' (walkEndpoint ε v g) (φ (g⁻¹ * h)) := by
      rw [← hKey v g, ← liftWord_mul hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (exists_conjugating ε v g)⁻¹ * exists_conjugating ε v h = exists_conjugating ε (walkEndpoint ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have hDzQuot : (exists_conjugating ε' v (φ g))⁻¹ * exists_conjugating ε' v (φ h) = exists_conjugating ε' (walkEndpoint ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold weightDefect
    rw [m1, hDzQuot]
    have Dg := hD v (normalFormWord g)
    have hDTail := hD (walkEndpoint ε v g) (normalFormWord (g⁻¹ * h))
    have hDConcat := hD v (normalFormWord g ++ normalFormWord (g⁻¹ * h))
    rw [(normal_form_spec hN g).2] at Dg
    rw [(normal_form_spec hN (g⁻¹ * h)).2] at hDTail
    rw [abPotentialSum_append hw, word_product_append5, (normal_form_spec hN g).2, (normal_form_spec hN (g⁻¹ * h)).2, mul_inv_cancel_left] at hDConcat
    linarith

end ArithmeticCore.MilnorWood2.Monodromy
