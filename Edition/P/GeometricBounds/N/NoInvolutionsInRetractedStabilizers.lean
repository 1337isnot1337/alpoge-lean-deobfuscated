/- Reading edition
Uses the central letter of a nonempty reduced palindrome to exclude nontrivial involutions
fixed by retraction and stabilizing a vertex when all edges are nondiagonal.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

open Equiv

namespace ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.RetractedStabilizers
open ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.Order

private theorem gen_mul_self2 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.InvolutionGroup d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.InvolutionGroup d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem wordProd_append3 {d : ℕ} (l l' : List (Fin d)) : wordProduct2 (l ++ l') = wordProduct2 l * wordProduct2 l' := by
  simp [wordProduct2]

private theorem wordProd_reverse2 {d : ℕ} (l : List (Fin d)) : wordProduct2 l.reverse = (wordProduct2 l)⁻¹ := by
  induction l with
  | nil => simp [wordProduct2]
  | cons a l ih =>
    rw [List.reverse_cons, wordProd_append3, ih]
    have h : wordProduct2 [a] = gen a := by simp [wordProduct2]
    have h' : wordProduct2 (a :: l) = gen a * wordProduct2 l := by simp [wordProduct2]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (gen_mul_self2 a)]

private theorem reduced_palindrome_eq_append_reverse {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → IsReducedWord l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hNonzero hr hp
    obtain ⟨b, hHeadMem, rfl⟩ := List.exists_cons_of_ne_nil hNonzero
    rcases List.eq_nil_or_concat hHeadMem with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [IsReducedWord])
    · have hrk : IsReducedWord (e :: k) := by
        unfold IsReducedWord at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem mul_self_ne_one_of_retracted_loop (hN : UniqueNormalization) (hW : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.InvolutionGroup (d + 2))
    (hWirtingerFix : exists_conjugating ε v g = g) (hSquareFix : walkEndpoint ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.InvolutionGroup (d + 2)),
      walkEndpoint ε z (g * h) = walkEndpoint ε (walkEndpoint ε z g) h ∧ exists_conjugating ε z (g * h) = exists_conjugating ε z g * exists_conjugating ε (walkEndpoint ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have hRevEq : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold IsReducedWord at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [wordProd_reverse2, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have hNonzero : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [wordProduct2])
  obtain ⟨u, a, hu⟩ := reduced_palindrome_eq_append_reverse l.length l rfl hNonzero hr hRevEq
  have hg' : g = wordProduct2 u * gen a * (wordProduct2 u)⁻¹ := by
    rw [← hw, hu, wordProd_append3, ← wordProd_reverse2]
    simp [wordProduct2, mul_assoc]
  set h := wordProduct2 u
  set w := walkEndpoint ε v h
  have hinj : ∀ z z', walkEndpoint ε z h⁻¹ = walkEndpoint ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : walkEndpoint ε (walkEndpoint ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : walkEndpoint ε (walkEndpoint ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have hSquareEq : walkEndpoint ε v g = walkEndpoint ε (edgeSwap (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have hSquareInv : walkEndpoint ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : edgeSwap (ε a) w = w := hinj _ _ (by rw [← hSquareEq, hSquareFix, hSquareInv])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [edgeSwap, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have hGenEq : exists_conjugating ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← hWirtingerFix, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, hGenEq, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.RetractedStabilizers
