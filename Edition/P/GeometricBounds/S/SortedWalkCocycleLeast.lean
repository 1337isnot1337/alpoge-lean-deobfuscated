/- Reading edition
Analyzes edge walks along sorted generator lists, proving append decomposition and head
bounds, and evaluates orientation signs, to derive the minimality property of the cocycle
on retracted products.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

open ArithmeticCore.MilnorWood2.Order

namespace ArithmeticCore.MilnorWood2.Monodromy

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma walkTrace_sublist (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (walkTrace ε v l).2.Sublist l
  | _, [] => by simp [walkTrace]
  | v, i :: l => by
    unfold walkTrace
    split_ifs
    · exact (walkTrace_sublist ε _ l).cons_cons i
    · exact (walkTrace_sublist ε v l).cons i

private lemma walk_append (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    walkTrace ε v (u ++ w) = ((walkTrace ε (walkTrace ε v u).1 w).1, (walkTrace ε v u).2 ++ (walkTrace ε (walkTrace ε v u).1 w).2)
  | _, [], _ => by simp [walkTrace]
  | v, i :: u, w => by
    simp only [List.cons_append, walkTrace]
    split_ifs <;> simp [walk_append ε _ u w]

private lemma walk_endpoint_mem_of_full (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (walkTrace ε v (u ++ c :: w)).2 = u ++ c :: w) : (walkTrace ε v u).1 ∈ ε c := by
  rw [walk_append] at h
  have h1 := (walkTrace_sublist ε v u).length_le
  have h2 := (walkTrace_sublist ε (walkTrace ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (walkTrace ε (walkTrace ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (walkTrace_sublist ε (walkTrace ε v u).1 w).length_le
  simp only [walkTrace, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma sorted_walk_split_head_le (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u combined_hypotheses : List (Fin d)), (walkTrace ε v L).2 = u ++ combined_hypotheses → ∀ j ∈ L, (walkTrace ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, combined_hypotheses.head? = some b ∧ b ≤ j
  | [], _, v, u, combined_hypotheses, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, combined_hypotheses, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (walkTrace ε w L).2, i < a := fun w a ha => hL.1 a ((walkTrace_sublist ε w L).subset ha)
    by_cases hWitness : v ∈ ε i
    · simp only [walkTrace, hWitness, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (walkTrace ε (edgeSwap (ε i) v) u').1 ∈ ε j := by simpa [walkTrace, hWitness] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (walkTrace ε (edgeSwap (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine sorted_walk_split_head_le ε L hL.2 _ u' combined_hypotheses hK j hj hx' ?_
          intro a ha2
          rcases u' with _ | ⟨b, u''⟩
          · simp at ha2
          · exact ha a (by rw [List.getLast?_cons_cons]; exact ha2)
    · simp only [walkTrace, hWitness, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact hWitness (by simpa [walkTrace] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (walkTrace ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact sorted_walk_split_head_le ε L hL.2 v u combined_hypotheses hK j hj hx ha

private lemma orientSign_of_lt {a b : Fin d} (h : a < b) : exists_power_series_correction (some a) (some b) = 1 := by
  simp only [exists_power_series_correction]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma orientSign_of_gt {a b : Fin d} (h : b < a) : exists_power_series_correction (some a) (some b) = -1 := by
  simp only [exists_power_series_correction]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem coxeter_cocycle_least : wordLawsImpliesLeastDefect := by
  intro hNF hAux hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, hSplit, hRest⟩ := hAux (d + 2)
  have hSorted : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (walkTrace ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    hSorted.sublist (walkTrace_sublist ε v _)
  have hδ : exists_conjugating ε v (subsetWord S) = wordProduct2 (walkTrace ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : IsReducedWord (normalFormWord (exists_conjugating ε v h)) ∧ wordProduct2 (normalFormWord (exists_conjugating ε v h)) = exists_conjugating ε v h := by
    unfold normalFormWord
    exact Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = exists_conjugating ε v h) (hNF _ _).exists
  have hProp := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ normalFormWord (exists_conjugating ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (exists_conjugating ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', hDecomp⟩ := hSplit (walkTrace ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (normalFormWord (exists_conjugating ε v h))
  rw [hδ, ← hr.2, hK, hr', hRest u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) hDecomp]
  have hListAux := sorted_walk_split_head_le ε _ hSorted v u v' hK
  have hOrder : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [orientSign_of_lt (hOrder a (by simp [hu]) b rfl)]
        simp [exists_power_series_correction]
  · have hx : (walkTrace ε v u).1 ∈ ε c := walk_endpoint_mem_of_full ε v u w'' c (by rw [← hr']; exact hProp)
    have hcMem : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => hDecomp b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, hLe55⟩ := hListAux c hcMem hx (by simp [hu])
      rw [hb, List.head?_cons, orientSign_of_lt (lt_of_le_of_ne hLe55 (hbc b hb))]
      simp [exists_power_series_correction]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : IsReducedWord (u ++ c :: w''))
        rw [IsReducedWord, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, hLe55⟩ := hListAux c hcMem hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, orientSign_of_lt (hOrder a (by simp [hu]) b (by simp [hb])),
          orientSign_of_lt (lt_of_le_of_ne hLe55 (hbc b hb)), orientSign_of_lt hlt]
        norm_num
      · rcases hWitness : v'.head? with _ | b
        · rw [List.head?_cons, orientSign_of_gt hlt]
          simp [exists_power_series_correction]
        · have hab := hOrder a (by simp [hu]) b (by simp [hWitness])
          rw [List.head?_cons, orientSign_of_lt hab, orientSign_of_gt (hlt.trans hab), orientSign_of_gt hlt]
          norm_num

end ArithmeticCore.MilnorWood2.Monodromy
