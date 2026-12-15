/- Reading edition
Constructs opposite permutation homomorphisms on vertices and vertex-group pairs from
involutive swaps, relates them to word tracing, and derives the full action and cocycle
axioms from unique normal forms.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : InvolutionGroup d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem inv_gen2 (i : Fin d) : (gen i)⁻¹ = (gen i : InvolutionGroup d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem evalWord_cons (i : Fin d) (l : List (Fin d)) : wordProduct2 (i :: l) = gen i * wordProduct2 l := by
  simp [wordProduct2]

private theorem evalWord_append (l m : List (Fin d)) : wordProduct2 (l ++ m) = wordProduct2 l * wordProduct2 m := by
  simp [wordProduct2]

private theorem evalWord_reverse (l : List (Fin d)) : wordProduct2 l.reverse = (wordProduct2 l)⁻¹ := by
  induction l with
  | nil => simp [wordProduct2]
  | cons i l ih =>
    rw [List.reverse_cons, evalWord_append, ih, evalWord_cons i l, mul_inv_rev, inv_gen2]
    simp [wordProduct2]

private theorem reflect_mul_self (e : Sym2 V) : edgeSwap e * edgeSwap e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [edgeSwap, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem reflect_of_not_mem {e : Sym2 V} {v : V} (h : v ∉ e) : edgeSwap e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [edgeSwap, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem reflect_mem_iff (e : Sym2 V) (v : V) : edgeSwap e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [edgeSwap, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def genCocycle (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : InvolutionGroup d := if v ∈ ε i then gen i else 1

private def liftStep4 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × InvolutionGroup d) : V × InvolutionGroup d :=
  (edgeSwap (ε i) x.1, x.2 * genCocycle ε i x.1)

private theorem liftedStep_involutive (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (liftStep4 ε i) := by
  rintro ⟨v, w⟩
  have h1 : edgeSwap (ε i) (edgeSwap (ε i) v) = v := by
    rw [← Perm.mul_apply, reflect_mul_self, Perm.one_apply]
  have h2 : genCocycle ε i (edgeSwap (ε i) v) = genCocycle ε i v := by
    simp only [genCocycle, reflect_mem_iff]
  have h3 : genCocycle ε i v * genCocycle ε i v = 1 := by
    unfold genCocycle
    split_ifs <;> simp [gen_mul_self]
  show (edgeSwap (ε i) (edgeSwap (ε i) v), w * genCocycle ε i v * genCocycle ε i (edgeSwap (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def liftedStepPerm (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × InvolutionGroup d) :=
  Function.Involutive.toPerm (liftStep4 ε i) (liftedStep_involutive ε i)

private theorem liftedStepPerm_mul_self (ε : Fin d → Sym2 V) (i : Fin d) : liftedStepPerm ε i * liftedStepPerm ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact liftedStep_involutive ε i x

private def actHom (ε : Fin d → Sym2 V) : InvolutionGroup d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (edgeSwap (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, reflect_mul_self, op_one])

private def liftedActHom (ε : Fin d → Sym2 V) : InvolutionGroup d →* (Perm (V × InvolutionGroup d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (liftedStepPerm ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, liftedStepPerm_mul_self, op_one])

private theorem actHom_gen (ε : Fin d → Sym2 V) (i : Fin d) : actHom ε (gen i) = op (edgeSwap (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem liftedActHom_gen (ε : Fin d → Sym2 V) (i : Fin d) : liftedActHom ε (gen i) = op (liftedStepPerm ε i) :=
  PresentedGroup.toGroup.of _

private theorem actHom_evalWord_unop (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (actHom ε (wordProduct2 l)).unop v = (walkTrace ε v l).1 := by
  induction l generalizing v with
  | nil => simp [wordProduct2, walkTrace]
  | cons i l ih =>
    rw [evalWord_cons, map_mul, unop_mul, Perm.mul_apply, actHom_gen, unop_op, ih]
    by_cases hWitness : v ∈ ε i
    · simp [walkTrace, hWitness]
    · simp [walkTrace, hWitness, reflect_of_not_mem hWitness]

private theorem liftedActHom_evalWord_unop (ε : Fin d → Sym2 V) (v : V) (w : InvolutionGroup d) (l : List (Fin d)) :
    (liftedActHom ε (wordProduct2 l)).unop (v, w) = ((walkTrace ε v l).1, w * wordProduct2 (walkTrace ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [wordProduct2, walkTrace]
  | cons i l ih =>
    rw [evalWord_cons, map_mul, unop_mul, Perm.mul_apply, liftedActHom_gen, unop_op]
    show (liftedActHom ε (wordProduct2 l)).unop (edgeSwap (ε i) v, w * genCocycle ε i v) = _
    rw [ih]
    by_cases hWitness : v ∈ ε i
    · simp [walkTrace, hWitness, genCocycle, evalWord_cons, mul_assoc]
    · simp [walkTrace, hWitness, genCocycle, reflect_of_not_mem hWitness]

private theorem traceWord_sublist (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (walkTrace ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    by_cases hWitness : v ∈ ε i
    · simp only [walkTrace, hWitness, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [walkTrace, hWitness, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem trace_idempotent (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    walkTrace ε v (walkTrace ε v l).2 = walkTrace ε v l := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    by_cases hWitness : v ∈ ε i
    · simp only [walkTrace, hWitness, ↓reduceIte, ih]
    · simp only [walkTrace, hWitness, ↓reduceIte, ih]

private theorem exists_reduced_subword (l : List (Fin d)) :
    ∃ l', IsReducedWord l' ∧ wordProduct2 l' = wordProduct2 l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [evalWord_cons, evalWord_cons, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [evalWord_cons, ← hw, evalWord_cons, ← mul_assoc, gen_mul_self, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [evalWord_cons, hw, evalWord_cons]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem evalWord_mem_sub {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    wordProduct2 l ∈ sub2 S := by
  induction l with
  | nil => simp [wordProduct2, (sub2 S).one_mem]
  | cons i l ih =>
    rw [evalWord_cons]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem exists_word_of_mem_sub {S : Finset (Fin d)} {g : InvolutionGroup d} (hg : g ∈ sub2 S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ wordProduct2 l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [wordProduct2]⟩
  | one => exact ⟨[], by simp, by simp [wordProduct2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), evalWord_append l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), evalWord_reverse l⟩

private theorem normalWord_spec (hn : UniqueNormalization) (g : InvolutionGroup d) : IsReducedWord (normalFormWord g) ∧ wordProduct2 (normalFormWord g) = g :=
  Classical.epsilon_spec (p := fun l => IsReducedWord l ∧ wordProduct2 l = g) (hn d g).exists

private theorem normalWord_evalWord (hn : UniqueNormalization) {l : List (Fin d)} (hl : IsReducedWord l) : normalFormWord (wordProduct2 l) = l :=
  (hn d (wordProduct2 l)).unique (normalWord_spec hn (wordProduct2 l)) ⟨hl, rfl⟩

private theorem act_eq_actHom_unop (hn : UniqueNormalization) (ε : Fin d → Sym2 V) (v : V) (g : InvolutionGroup d) :
    walkEndpoint ε v g = (actHom ε g).unop v := by
  have h := actHom_evalWord_unop ε v (normalFormWord g)
  rw [(normalWord_spec hn g).2] at h
  exact h.symm

private theorem liftedActHom_unop_eq (hn : UniqueNormalization) (ε : Fin d → Sym2 V) (v : V) (w g : InvolutionGroup d) :
    (liftedActHom ε g).unop (v, w) = (walkEndpoint ε v g, w * exists_conjugating ε v g) := by
  have h := liftedActHom_evalWord_unop ε v w (normalFormWord g)
  rw [(normalWord_spec hn g).2] at h
  exact h

theorem action_cocycle_of_normal_form : normalFormImpliesWordAction := by
  intro hn
  unfold wordActionLaws ForAllEdgeLabelings
  intro d V _ _ ε v
  have hGenerated2 : ∀ l, walkEndpoint ε v (wordProduct2 l) = (walkTrace ε v l).1 ∧ exists_conjugating ε v (wordProduct2 l) = wordProduct2 (walkTrace ε v l).2 := by
    intro l
    have h := (liftedActHom_unop_eq hn ε v 1 (wordProduct2 l)).symm.trans (liftedActHom_evalWord_unop ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have hBase4 := liftedActHom_unop_eq hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at hBase4
  have hDegreeLe : ∀ g, exists_conjugating ε v (exists_conjugating ε v g) = exists_conjugating ε v g := by
    intro g
    show exists_conjugating ε v (wordProduct2 (walkTrace ε v (normalFormWord g)).2) = wordProduct2 (walkTrace ε v (normalFormWord g)).2
    rw [(hGenerated2 _).2, trace_idempotent]
  refine ⟨hGenerated2, hBase4.1.symm, hBase4.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, hDegreeLe g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : wordProduct2 [i] = gen i := by simp [wordProduct2]
    obtain ⟨h1, h2⟩ := hGenerated2 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases hWitness : v ∈ ε i
    · simp [walkTrace, hWitness, wordProduct2]
    · simp [walkTrace, hWitness, wordProduct2, reflect_of_not_mem hWitness]
  · have h3 := liftedActHom_unop_eq hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, liftedActHom_unop_eq hn, liftedActHom_unop_eq hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show walkEndpoint ε v (wordProduct2 (walkTrace ε v (normalFormWord g)).2) = (walkTrace ε v (normalFormWord g)).1
    rw [(hGenerated2 _).1, trace_idempotent]
  · have hsub := traceWord_sublist ε v (normalFormWord (exists_conjugating ε v g))
    have hw : wordProduct2 (walkTrace ε v (normalFormWord (exists_conjugating ε v g))).2 = exists_conjugating ε v g := hDegreeLe g
    obtain ⟨l', hl', hEval87, hlen, -⟩ := exists_reduced_subword (walkTrace ε v (normalFormWord (exists_conjugating ε v g))).2
    have hWordEq : normalFormWord (exists_conjugating ε v g) = l' := by rw [← hw, ← hEval87, normalWord_evalWord hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length hWordEq).trans_le hlen)
  · rw [act_eq_actHom_unop hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, hLogS, rfl⟩ := exists_word_of_mem_sub hg
    obtain ⟨l', hl', hEval87, -, hmem⟩ := exists_reduced_subword l
    have hWordEq : normalFormWord (wordProduct2 l) = l' := by rw [← hEval87, normalWord_evalWord hn hl']
    have hS : ∀ i ∈ normalFormWord (wordProduct2 l), i ∈ S := by
      rw [hWordEq]
      exact fun i hi => hLogS i (hmem i hi)
    exact ⟨evalWord_mem_sub (l := (walkTrace ε v (normalFormWord (wordProduct2 l))).2) fun i hi => hS i ((traceWord_sublist ε v _).subset hi), hS⟩

end ArithmeticCore.MilnorWood2.Monodromy
