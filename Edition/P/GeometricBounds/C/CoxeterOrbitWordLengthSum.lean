/- Reading edition
Shows that the normal-form words of the monodromy cocycle are strictly increasing and
their lengths along a finite orbit of the Coxeter element sum to 2N − 2.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.OrbitLengthSum
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma walkTrace_sublist5 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (walkTrace ε v l).2.Sublist l
  | _, [] => by simp [walkTrace]
  | v, i :: l => by
    unfold walkTrace
    split_ifs
    · exact (walkTrace_sublist5 ε _ l).cons_cons i
    · exact (walkTrace_sublist5 ε v l).cons i

private lemma normalFormWord_spec3 (hN : UniqueNormalization) (g : Order.InvolutionGroup d) : IsReducedWord (normalFormWord g) ∧ wordProduct2 (normalFormWord g) = g :=
  Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = g) (hN d g).exists

private lemma normalFormWord_eq_of_reduced (hN : UniqueNormalization) {g : Order.InvolutionGroup d} {l : List (Fin d)} (hl : IsReducedWord l) (hw : wordProduct2 l = g) :
    normalFormWord g = l :=
  (hN d g).unique (normalFormWord_spec3 hN g) ⟨hl, hw⟩

private lemma pairSign_of_lt {a b : Fin d} (h : a < b) : exists_power_series_correction (some a) (some b) = 1 := by
  simp only [exists_power_series_correction]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma fineCoordinates_add_one_eq_length : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → wordWeight l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [wordWeight]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := fineCoordinates_add_one_eq_length (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [wordWeight, List.length_cons] at ih ⊢
    rw [pairSign_of_lt hab]
    push_cast at ih ⊢
    omega

private lemma normalForm_cocycle_pairwise_lt (hN : UniqueNormalization) (hW : wordActionLaws) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (normalFormWord (exists_conjugating ε w (subsetWord S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (walkTrace_sublist5 ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have hDzEq : exists_conjugating ε w (subsetWord S) = wordProduct2 (walkTrace ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [hDzEq, normalFormWord_eq_of_reduced hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem orbit_cocycle_length_sum (hN : UniqueNormalization) (hB : ReducedWordWeightProperties) (hW : wordActionLaws) (hBC : coxeterTraceLengthLaws)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (hNPos38 : 0 < N) (h1 : exists_conjugating ε v (subsetWord S ^ N) = 1)
    (hNotOne2 : ∀ j, 0 < j → j < N → exists_conjugating ε v (subsetWord S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((normalFormWord (exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ j)) (subsetWord S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, exists_conjugating ε w (g * h) = exists_conjugating ε w g * exists_conjugating ε (walkEndpoint ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have hOneNil : normalFormWord (1 : Order.InvolutionGroup (d + 2)) = [] := normalFormWord_eq_of_reduced hN (by simp [IsReducedWord]) (by simp [wordProduct2])
  have hlen : ∀ w, exists_conjugating ε w (subsetWord S) ≠ 1 →
      reducedWordWeight (exists_conjugating ε w (subsetWord S)) = ((normalFormWord (exists_conjugating ε w (subsetWord S))).length : ℤ) - 1 := by
    intro w hw
    have hNonzero : normalFormWord (exists_conjugating ε w (subsetWord S)) ≠ [] := by
      intro h
      apply hw
      rw [← (normalFormWord_spec3 hN (exists_conjugating ε w (subsetWord S))).2, h]
      simp [wordProduct2]
    have := fineCoordinates_add_one_eq_length _ (normalForm_cocycle_pairwise_lt hN hW ε S w) hNonzero
    show wordWeight (normalFormWord _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, hOneNil]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact hNotOne2 j (by omega) (by omega))
    have hsplit : exists_conjugating ε v (subsetWord S ^ (n + 1 + 1)) =
        exists_conjugating ε v (subsetWord S ^ (n + 1)) * exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ (n + 1))) (subsetWord S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have hNonzero : exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ (n + 1))) (subsetWord S) ≠ 1 := by
      intro h
      exact hNotOne2 (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ hNonzero] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.OrbitLengthSum
