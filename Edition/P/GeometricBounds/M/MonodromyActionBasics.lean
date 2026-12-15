/- Reading edition
Collects basic facts about normal forms, reduced-word weights, edge reflections, and the
monodromy action and cocycle, including invariance of the point action under a Hurwitz
move.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy.MonodromyBasics
open ArithmeticCore.MilnorWood2.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma gen_mul_self (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma word_product_cons4 (x : Fin d) (l : List (Fin d)) : wordProduct2 (x :: l) = gen x * wordProduct2 l := by
  simp [wordProduct2]

lemma word_product_append5 (l m : List (Fin d)) : wordProduct2 (l ++ m) = wordProduct2 l * wordProduct2 m := by
  simp [wordProduct2]

lemma normal_form_spec (hN : UniqueNormalization) (g : InvolutionGroup d) : IsReducedWord (normalFormWord g) ∧ wordProduct2 (normalFormWord g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma normal_form_eq_of_reduced (hN : UniqueNormalization) {g : InvolutionGroup d} {l : List (Fin d)} (hl : IsReducedWord l) (h : wordProduct2 l = g) :
    normalFormWord g = l :=
  (hN d g).unique (normal_form_spec hN g) ⟨hl, h⟩

lemma normalForm_one (hN : UniqueNormalization) : normalFormWord (1 : InvolutionGroup d) = [] :=
  normal_form_eq_of_reduced hN List.isChain_nil (by simp [wordProduct2])

lemma eq_nil_of_eval_eq_one (hN : UniqueNormalization) {l : List (Fin d)} (hl : IsReducedWord l) (h : wordProduct2 l = 1) :
    l = [] := by
  rw [← normal_form_eq_of_reduced hN hl h, normalForm_one hN]

lemma reducedWordWeight_def (g : InvolutionGroup d) : reducedWordWeight g = wordWeight (normalFormWord g) := rfl

lemma reduced_word_weight_of_reduced (hN : UniqueNormalization) {l : List (Fin d)} (hl : IsReducedWord l) : reducedWordWeight (wordProduct2 l) = wordWeight l := by
  rw [reducedWordWeight_def, normal_form_eq_of_reduced hN hl rfl]

lemma reflect_map_eq_conj (e : Sym2 V) (σ : Perm V) : edgeSwap (e.map σ) = σ * edgeSwap e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [edgeSwap, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma reflect_reflect2 (e : Sym2 V) (v : V) : edgeSwap e (edgeSwap e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [edgeSwap, Sym2.lift_mk, swap_apply_self]

lemma reflect_eq_self_of_not_mem {e : Sym2 V} {v : V} (hWitness : v ∉ e) : edgeSwap e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at hWitness
    simp [edgeSwap, Sym2.lift_mk, swap_apply_of_ne_of_ne hWitness.1 hWitness.2]

section Laws
variable [Fintype V] (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma square_point_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma liftWord_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma square_point_one (v : V) : walkEndpoint ε v 1 = v := (hw d V ε v).2.1

lemma lift_word_one (v : V) : exists_conjugating ε v 1 = 1 := (hw d V ε v).2.2.1

lemma square_point_gen (v : V) (i : Fin (d + 2)) : walkEndpoint ε v (gen i) = edgeSwap (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma lift_word_gen (v : V) (i : Fin (d + 2)) : exists_conjugating ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma action_eq_of_cocycle_eq_one {v : V} {g : Order.InvolutionGroup (d + 2)} (h : exists_conjugating ε v g = 1) : walkEndpoint ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, square_point_one hw]

lemma cocycle_mem_closure {S : Finset (Fin (d + 2))} {v : V} {g : Order.InvolutionGroup (d + 2)} (hg : g ∈ sub2 S) :
    exists_conjugating ε v g ∈ sub2 S ∧ ∀ i ∈ normalFormWord (exists_conjugating ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (exists_conjugating ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.InvolutionGroup (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma action_hurwitz_invariant (hN : UniqueNormalization) (hw : wordActionLaws) (hφ : IsAdjacentSwapLift a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (edgeSwap (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε' v (φ g) = walkEndpoint ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), walkEndpoint ε' v (φ (gen i)) = edgeSwap (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, square_point_gen hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, square_point_mul hw, square_point_mul hw, square_point_gen hw, square_point_gen hw, square_point_gen hw, hb, ha, reflect_map_eq_conj]
      simp [Perm.mul_apply, reflect_reflect2]
    rw [(hφ.2.2.2 i hia hib), square_point_gen hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), walkEndpoint ε' v (φ (wordProduct2 l)) = walkEndpoint ε v (wordProduct2 l) := by
    intro l
    induction l with
    | nil => intro v; simp [wordProduct2, square_point_one hw]
    | cons i l ih =>
      intro v
      rw [word_product_cons4, map_mul, square_point_mul hw, square_point_mul hw, hgen, square_point_gen hw, ih]
  rw [← (normal_form_spec hN g).2]
  exact key _ v

end Swap

end ArithmeticCore.MilnorWood2.Monodromy.MonodromyBasics
