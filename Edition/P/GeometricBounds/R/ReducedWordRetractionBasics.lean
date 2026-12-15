/- Reading edition
Establishes basic facts about reduced words for products of involutive generators,
including reversal, uniqueness of normal forms, inverses, and endpoint conditions for
retracted edge walks, then builds an explicit edge weight.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.H.HurwitzMoveCocycleTransport
import P.GeometricBounds.T.TwoLetterBraidAutomorphismWeights

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma gen_mul_self (i : Fin d) : gen i * gen i = (1 : Order.InvolutionGroup d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma inv_gen (i : Fin d) : (gen i)⁻¹ = (gen i : Order.InvolutionGroup d) :=
  inv_eq_of_mul_eq_one_left (gen_mul_self i)

private lemma wordProd_reverse (l : List (Fin d)) : wordProduct2 l.reverse = (wordProduct2 l)⁻¹ := by
  rw [wordProduct2, wordProduct2, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, inv_gen]

private lemma reduced_reverse {l : List (Fin d)} (h : IsReducedWord l) : IsReducedWord l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma normalFormWord_spec (hN : UniqueNormalization) (g : Order.InvolutionGroup d) : IsReducedWord (normalFormWord g) ∧ wordProduct2 (normalFormWord g) = g :=
  Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = g) (hN d g).exists

private lemma normalForm_eq_of_reduced (hN : UniqueNormalization) {l : List (Fin d)} (hl : IsReducedWord l) {g : Order.InvolutionGroup d}
    (h : wordProduct2 l = g) : normalFormWord g = l :=
  (hN d g).unique (normalFormWord_spec hN g) ⟨hl, h⟩

private lemma normalForm_inv (hN : UniqueNormalization) (g : Order.InvolutionGroup d) : normalFormWord g⁻¹ = (normalFormWord g).reverse :=
  normalForm_eq_of_reduced hN (reduced_reverse (normalFormWord_spec hN g).1) (by rw [wordProd_reverse, (normalFormWord_spec hN g).2])

private lemma walk_word_length_le (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (walkTrace ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    rw [walkTrace]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma mem_edge_of_walk_head_full (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (walkTrace ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra hWitness
  have hl := walk_word_length_le ε v l
  rw [walkTrace, ite_eq_right hWitness] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem retract_normalForm_endpoints (hN : UniqueNormalization) (hW : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.InvolutionGroup (d + 2)) (hg : g ∈ sub2 S) :
    (∀ i, (normalFormWord (exists_conjugating ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (normalFormWord (exists_conjugating ε v g)).getLast? = some i → walkEndpoint ε v g ∈ ε i) ∧ ∀ i ∈ normalFormWord (exists_conjugating ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.InvolutionGroup (d + 2)) i, (normalFormWord (exists_conjugating ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : normalFormWord (exists_conjugating ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact mem_edge_of_walk_head_full ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : exists_conjugating ε (walkEndpoint ε v g) g⁻¹ = (exists_conjugating ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (walkEndpoint ε v g) g⁻¹ i
    rw [hinv, normalForm_inv hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (exists_conjugating ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem exists_edge_indicator_weight : adjacentWeightImpliesPairChange := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨hWeightA, hWeightB⟩ := imports2.adjacentPairWeightChange.HurwitzMoveTransport.action_cocycle_transport hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨hWeightA, ?_⟩
  rw [hWeightB]
  obtain ⟨hhead, hlast, hTail⟩ := retract_normalForm_endpoints hN hW ε {a, b} v g hg
  have hMemAB : ∀ i ∈ normalFormWord (exists_conjugating ε v g), i = a ∨ i = b := fun i hi => by simpa using hTail i hi
  obtain ⟨D2, hBranch, D1⟩ := imports2.adjacentPairWeightChange.TwoLetterAutomorphism.reducedWordWeight_under_braid_aut hN hB φ hφ (exists_conjugating ε v g) hMemAB
  by_cases hx : exists_conjugating ε v g = 1
  · have hw : walkEndpoint ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [inv_gen, gen_mul_self]
  have hListNe : normalFormWord (exists_conjugating ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (normalFormWord_spec hN (exists_conjugating ε v g)).2, h]
    rfl
  have hHead : v ∉ ε a → (normalFormWord (exists_conjugating ε v g)).head? = some b := by
    intro hva
    rcases hi : (normalFormWord (exists_conjugating ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) hListNe
    · rcases hMemAB i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have hLast : walkEndpoint ε v g ∉ ε a → (normalFormWord (exists_conjugating ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (normalFormWord (exists_conjugating ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) hListNe
    · rcases hMemAB i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases hWitness : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : walkEndpoint ε v g ∈ ε b ∧ walkEndpoint ε v g ∉ ε a
  · obtain ⟨hw1, hValEq45⟩ := D1 (hHead hWitness.2) (hLast hw.2)
    simp only [ite_eq_left hWitness, ite_eq_left hw, inv_gen]
    exact ⟨⟨fun h => absurd h hValEq45, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, hValEq45⟩ := D2 (hHead hWitness.2)
    simp only [ite_eq_left hWitness, ite_eq_right hw, inv_gen, mul_one]
    exact ⟨⟨fun h => absurd h hValEq45, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, hValEq45⟩ := hBranch (hLast hw.2)
    simp only [ite_eq_right hWitness, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h hValEq45, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right hWitness, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end ArithmeticCore.MilnorWood2.Monodromy
