/- Reading edition
Tracks how the reduced-word weight changes when a braid-type automorphism swaps two
adjacent generators, using letter swapping on two-letter words and the sign of index
differences.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy.imports2.adjacentPairWeightChange.TwoLetterAutomorphism
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

variable {d : ℕ}

private lemma gen_mul_self (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma gen_mul_gen_mul (x : Fin d) (g : InvolutionGroup d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private lemma wordProd_nil2 : wordProduct2 ([] : List (Fin d)) = 1 := by simp [wordProduct2]

private lemma wordProd_cons2 (x : Fin d) (l : List (Fin d)) : wordProduct2 (x :: l) = gen x * wordProduct2 l := by
  simp [wordProduct2]

private lemma wordProd_append4 (l m : List (Fin d)) : wordProduct2 (l ++ m) = wordProduct2 l * wordProduct2 m := by
  simp [wordProduct2]

private lemma fineCoordinates_cons (x : Fin d) (l : List (Fin d)) :
    wordWeight (x :: l) = exists_power_series_correction (some x) l.head? + wordWeight l := by
  cases l <;> rfl

private def otherIndex2 (a b i : Fin d) : Fin d := if i = a then b else a

private def indicatorSome (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma indicatorSome_self (b : Fin d) : indicatorSome b (some b) = 1 := by simp [indicatorSome]

private lemma indicatorSome_of_ne {a b : Fin d} (h : a ≠ b) : indicatorSome b (some a) = 0 := by
  simp [indicatorSome, h]

private lemma otherLetter_apply_left (a b : Fin d) : otherIndex2 a b a = b := by simp [otherIndex2]

private lemma otherLetter_apply_right {a b : Fin d} (h : a ≠ b) : otherIndex2 a b b = a := by
  simp [otherIndex2, Ne.symm h]

private lemma orientSign_succ {a b : Fin d} (hab : (b : ℕ) = a + 1) : exists_power_series_correction (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma orientSign_succ_rev {a b : Fin d} (hab : (b : ℕ) = a + 1) : exists_power_series_correction (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma fineCoordinates_two_letter {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : IsReducedWord l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : wordWeight l = indicatorSome b l.getLast? - indicatorSome b l.head? := by
  have hNonzero : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [wordWeight, indicatorSome]
  | cons x t ih =>
    cases t with
    | nil => simp [wordWeight, indicatorSome]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [fineCoordinates_cons, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [orientSign_succ hab, indicatorSome_self, indicatorSome_of_ne hNonzero]; ring
      · rw [orientSign_succ_rev hab, indicatorSome_self, indicatorSome_of_ne hNonzero]; ring
      · exact absurd rfl h'.1

private lemma isChain_map_otherLetter {a b : Fin d} (hNonzero : a ≠ b) : ∀ l : List (Fin d), IsReducedWord l → (∀ i ∈ l, i = a ∨ i = b) →
    IsReducedWord (l.map (otherIndex2 a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := isChain_map_otherLetter hNonzero (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [otherLetter_apply_left, otherLetter_apply_right hNonzero]; exact Ne.symm hNonzero
      · rw [otherLetter_apply_left, otherLetter_apply_right hNonzero]; exact hNonzero
      · exact absurd rfl h'.1

private lemma mem_map_otherLetter_two_letter {a b : Fin d} (hNonzero : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (otherIndex2 a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [otherLetter_apply_left]; exact Or.inr rfl
  · rw [otherLetter_apply_right hNonzero]; exact Or.inl rfl

private lemma conj_aut_evalWord_map {a b : Fin d} (hNonzero : a ≠ b) (φ : MulAut (InvolutionGroup d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (wordProduct2 l) * gen b = wordProduct2 (l.map (otherIndex2 a b))
  | [], _ => by simp [wordProd_nil2, gen_mul_self]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (otherIndex2 a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, otherLetter_apply_left, mul_assoc, gen_mul_gen_mul]
        · rw [hb, otherLetter_apply_right hNonzero]; simp only [mul_assoc, gen_mul_gen_mul, gen_mul_self, mul_one]
      rw [wordProd_cons2, map_mul, List.map_cons, wordProd_cons2,
        ← conj_aut_evalWord_map hNonzero φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, gen_mul_gen_mul]

theorem reducedWordWeight_under_braid_aut (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) {a b : Fin d}
    (φ : MulAut (Order.InvolutionGroup d)) (hφ : IsAdjacentSwapLift a b φ) (x : Order.InvolutionGroup d) (hl : ∀ i ∈ normalFormWord x, i = a ∨ i = b) :
    ((normalFormWord x).head? = some b → reducedWordWeight (gen b * φ x) = reducedWordWeight x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((normalFormWord x).getLast? = some b → reducedWordWeight (φ x * gen b) = reducedWordWeight x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((normalFormWord x).head? = some b → (normalFormWord x).getLast? = some b →
      reducedWordWeight (gen b * φ x * gen b) = reducedWordWeight x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have hNonzero : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : IsReducedWord (normalFormWord x) ∧ wordProduct2 (normalFormWord x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : reducedWordWeight x = wordWeight (normalFormWord x) := rfl
  generalize normalFormWord x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have hWord : ∀ l, IsReducedWord l → (∀ i ∈ l, i = a ∨ i = b) →
      reducedWordWeight (wordProduct2 l) = indicatorSome b l.getLast? - indicatorSome b l.head? := fun l h hp => by
    rw [(hB d).1 l h, fineCoordinates_two_letter hab l h hp]
  have hTrivial : ∀ l : List (Fin d), IsReducedWord l → wordProduct2 l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, wordProd_nil2⟩
  have hconj : gen b * φ x * gen b = wordProduct2 (r.map (otherIndex2 a b)) := by rw [← hx]; exact conj_aut_evalWord_map hNonzero φ ha hb r hl
  rw [hwx, fineCoordinates_two_letter hab r hr hl]
  have hy1 : gen b * φ x = wordProduct2 (r.map (otherIndex2 a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), gen_mul_self, mul_one]
  have hy2 : φ x * gen b = gen b * wordProduct2 (r.map (otherIndex2 a b)) := by
    rw [← hconj]; simp only [mul_assoc, gen_mul_gen_mul]
  have hFirst := isChain_map_otherLetter hNonzero r hr hl
  have hmp := mem_map_otherLetter_two_letter hNonzero r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨hLast, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : hLast ≠ [] := by rintro rfl; simp at hh; exact hNonzero hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ hLast, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have hLastEq4 : hLast.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have hHeadEq2 : hLast.head? = some b := by
        cases hLast with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, wordProd_append4, List.map_singleton, otherLetter_apply_left, mul_assoc, wordProd_cons2, wordProd_nil2,
        mul_one, gen_mul_self, mul_one]
      have hm0 := isChain_map_otherLetter hNonzero hLast hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [hWord _ hm0 (mem_map_otherLetter_two_letter hNonzero hLast hp0), List.getLast?_map, List.head?_map, hLastEq4, hHeadEq2]
        simp only [hh, Option.map_some, otherLetter_apply_right hNonzero, indicatorSome_self, indicatorSome_of_ne hNonzero]
        norm_num
      · exact (List.map_eq_nil_iff.mp (hTrivial _ hm0 e)) |> hr0
    ·
      have hChain18 : IsReducedWord ((hLast ++ [z]).map (otherIndex2 a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨hFirst, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, otherLetter_apply_right hNonzero, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact hNonzero
      have hw := hWord _ hChain18 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [wordProd_append4, wordProd_cons2, wordProd_nil2, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          otherLetter_apply_right hNonzero, Option.some_or, indicatorSome_self, indicatorSome_of_ne hNonzero]
        norm_num
      · have e' : wordProduct2 ((hLast ++ [z]).map (otherIndex2 a z) ++ [z]) = 1 := by
          rw [wordProd_append4, wordProd_cons2, wordProd_nil2, mul_one]; exact e
        simpa using hTrivial _ hChain18 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact hNonzero hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have hRightHead : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have hRightLast : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, otherLetter_apply_left, wordProd_cons2, gen_mul_gen_mul]
      have hm1 := isChain_map_otherLetter hNonzero r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [hWord _ hm1 (mem_map_otherLetter_two_letter hNonzero r1 hp1), List.getLast?_map, List.head?_map, hRightLast, hRightHead]
        simp only [hl', Option.map_some, otherLetter_apply_right hNonzero, indicatorSome_self, indicatorSome_of_ne hNonzero]
        norm_num
      · exact (List.map_eq_nil_iff.mp (hTrivial _ hm1 e)) |> hr1
    ·
      have hChain18 : IsReducedWord (z :: (z :: r1).map (otherIndex2 a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, hFirst⟩
        simp only [List.map_cons, List.head?_cons, otherLetter_apply_right hNonzero, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm hNonzero
      refine ⟨?_, fun e => ?_⟩
      · rw [← wordProd_cons2, (hB d).1 _ hChain18, fineCoordinates_cons, fineCoordinates_two_letter hab _ hFirst hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, otherLetter_apply_right hNonzero, orientSign_succ_rev hab,
          indicatorSome_self, indicatorSome_of_ne hNonzero]
        norm_num
      · rw [← wordProd_cons2] at e
        simpa using hTrivial _ hChain18 e
  · rw [hconj]
    have hw := hWord _ hFirst hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, otherLetter_apply_right hNonzero, indicatorSome_of_ne hNonzero, indicatorSome_self]
      norm_num
    · have := hTrivial _ hFirst e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end ArithmeticCore.MilnorWood2.Monodromy.imports2.adjacentPairWeightChange.TwoLetterAutomorphism
