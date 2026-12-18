/- Reading edition
Shows that vanishing of code polynomials is preserved between comparable tuples and that a
polynomial nonzero somewhere stays nonzero at a transcendental parameter. That gives a
code polynomial that is nonzero somewhere and vanishes at every parameter carrying an
auxiliary solution. The type name `SignedPolynomialCode` is a signed polynomial encoding,
not a search procedure.
-/

import P.Vojta.E.ExistentialPrependClosure

noncomputable section

namespace ArithmeticCore.Vojta.ParameterWitnessOfInputs

open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable

@[reducible] def TranscendentalOverCoordinates (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem val_mul (C : SignedPolynomialCorrectness) (p q : SignedPolynomialCode) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def prodCodes (l : List SignedPolynomialCode) : SignedPolynomialCode := l.foldr SignedPolynomialCode.mul [(false, [])]

theorem val_prod (C : SignedPolynomialCorrectness) (l : List SignedPolynomialCode) (u : ℕ → ℂ) :
    (prodCodes l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [prodCodes, SignedPolynomialCode.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact val_mul C p _ u

theorem val_eq_zero_iff_of_comparable (C : SignedPolynomialCorrectness) {u u' : ℕ → ℂ} (h : MutuallyComparable u u') (p : SignedPolynomialCode) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem val_ne_zero_of_transcendental (hEmbeddings : ComplexEmbeddingFacts) {p : SignedPolynomialCode} {x : ℕ → ℂ} {t : ℂ} (ht : TranscendentalOverCoordinates x t)
    (hp : ∃ t', p.val (prepend t' x) ≠ 0) : p.val (prepend t x) ≠ 0 :=
  fun h => ht ((hEmbeddings.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (hEmbeddings : ComplexEmbeddingFacts) (C : SignedPolynomialCorrectness) {x x' : ℕ → ℂ} (hs : MutuallyComparable x x') {p : SignedPolynomialCode}
    (hp : ∃ t, p.val (prepend t x) ≠ 0) : ∃ t, p.val (prepend t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hEmbeddings.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := hEmbeddings.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => val_ne_zero_of_transcendental hEmbeddings ht hp ((val_eq_zero_iff_of_comparable C (hEmbeddings.free x x' t t' hs ht ht') p).2 h)⟩

theorem exists_nontrivial_polynomial_vanishing (T : AuxiliaryInputs) (hEmbeddings : ComplexEmbeddingFacts) (hK : Compactness2) (G : List SignedPolynomialCode) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : TranscendentalOverCoordinates x t₁) (hG : ¬HasAuxiliarySolution G (prepend t₁ x)) :
    ∃ p : SignedPolynomialCode, (∃ t, p.val (prepend t x) ≠ 0) ∧ ∀ t, HasAuxiliarySolution G (prepend t x) → p.val (prepend t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨hTailCodeList, -, hEvalEq2⟩ := (definable_zero_locus2 T (interp_tree_val_tail_of_computable T (c := fun q : SignedPolynomialCode => q) Computable.id)).1
  obtain ⟨hPath, -, hEvalEqSnd⟩ := (definable_zero_locus2 T (interp_tree_val_tail_of_computable T (c := fun q : SignedPolynomialCode => q) Computable.id)).2
  obtain ⟨hCodeList, -, hEvalEq⟩ := (definable_zero_locus2 T (interp_tree_val_of_computable T (c := fun q : SignedPolynomialCode => q) Computable.id)).2
  let nz : SignedPolynomialCode → Prop := fun p => ∃ t, p.val (prepend t x) ≠ 0
  let F : SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit → List SignedPolynomialCode := Sum.elim (fun q => if q.val x = 0 then hTailCodeList q else hPath q)
    (Sum.elim (fun p => if nz p then hCodeList p else []) fun _ => G)
  let E' : ℕ → List SignedPolynomialCode := fun i => (decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) i).elim [] F
  have hEncodeEq : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, HasAuxiliarySolution [] u := fun u => ⟨u, by simp⟩
  have hFiniteSatisfiable : ∀ N, ∃ u, ∀ i ≤ N, HasAuxiliarySolution (E' i) u := by
    intro N
    let Ps : List SignedPolynomialCode := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := hEmbeddings.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (prodCodes Ps) := ⟨t₀, by
      rw [val_prod C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact val_ne_zero_of_transcendental hEmbeddings ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, hSolution, hProdValNeZero⟩ := hno _ hnz
    rw [val_prod C] at hProdValNeZero
    refine ⟨prepend t x, fun i hi => ?_⟩
    cases hd : decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show HasAuxiliarySolution (if q.val x = 0 then hTailCodeList q else hPath q) _
          rw [ite_eq_left hq]
          exact (hEvalEq2 q _).1 hq
        · show HasAuxiliarySolution (if q.val x = 0 then hTailCodeList q else hPath q) _
          rw [ite_eq_right hq]
          exact (hEvalEqSnd q _).1 hq
      · by_cases hp : nz p
        · show HasAuxiliarySolution (if nz p then hCodeList p else []) _
          rw [ite_eq_left hp]
          refine (hEvalEq p _).1 fun h0 => hProdValNeZero (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show HasAuxiliarySolution (if nz p then hCodeList p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact hSolution
  obtain ⟨u, hu⟩ := hK E' hFiniteSatisfiable
  have hTailWitness : MutuallyComparable x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit))
    rw [hEncodeEq] at hF
    change HasAuxiliarySolution (if r.val x = 0 then hTailCodeList r else hPath r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (hEvalEq2 r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((hEvalEqSnd r u).2 hF)⟩
  have ht' : TranscendentalOverCoordinates (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (hEmbeddings.relation _ _).1 halg
    have hNz3 : nz p := transfer hEmbeddings C (fun P => (hTailWitness P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit))
    rw [hEncodeEq] at hF
    change HasAuxiliarySolution (if nz p then hCodeList p else []) u at hF
    rw [ite_eq_left hNz3] at hF
    rw [prepend_head_tail] at hp0
    exact (hEvalEq p u).2 hF hp0
  have hGSolution : HasAuxiliarySolution G (prepend (u 0) fun i => u (i + 1)) := by
    rw [prepend_head_tail]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : SignedPolynomialCode ⊕ SignedPolynomialCode ⊕ Unit))
    rwa [hEncodeEq] at hF
  exact hG (hEmbeddings.shadow G _ _ (hEmbeddings.free _ x _ _ (fun P => (hTailWitness P).symm) ht' ht₁) hGSolution)

end ArithmeticCore.Vojta.ParameterWitnessOfInputs
