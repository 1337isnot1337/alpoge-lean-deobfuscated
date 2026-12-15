/- Reading edition
Proves that formula truth depends on finitely many coordinates and derives computability
of evaluation at zero and existential satisfiability from a decision hypothesis.
-/

import P.AdditionalResults.P.PadicFormulaQuantifiers

namespace Computable2.PadicFormulaComputability

open tailComplementSum

theorem interpTree_eval_congr {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : FieldTerm) :
    (∀ i ≤ t.centeredMatrixOfCode, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [FieldTerm.eval, FieldTerm.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [FieldTerm.eval, FieldTerm.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [FieldTerm.eval, FieldTerm.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [FieldTerm.eval, FieldTerm.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem getD_le_encode (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem satisfies_congr {p : ℕ} [Fact p.Prime] (φ : ValuedFieldFormula) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.centeredMatrixOfCode, v i = w i) → (φ.realizePadic p v ↔ φ.realizePadic p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [ValuedFieldFormula.realizePadic, ValuedFieldFormula.realizePadic, interpTree_eval_congr a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      interpTree_eval_congr b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [ValuedFieldFormula.realizePadic, ValuedFieldFormula.realizePadic, interpTree_eval_congr a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [ValuedFieldFormula.realizePadic, ValuedFieldFormula.realizePadic, interpTree_eval_congr a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | reindex2 k a ha =>
    exact fun h => ha fun i _ => h _ ((getD_le_encode k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : PadicPredicate2 A}

theorem computable_pred_at_zero (h : PadicSentencesDecidable) (hP : IsPadicDefinable P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (pred_comp h (g := fun x : ℕ × A => (x.1, (φ x.2).centeredMatrixOfCode))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (ValuedFieldFormula.eq_of_encode_eq e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem computablePred_prime_exists_of_diophantine (h : PadicSentencesDecidable) (hP : IsPadicDefinable P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (computable_pred_at_zero h (hP.exists_list (computable_succ hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, hWitness⟩ => ⟨(List.range (φ x.2).centeredMatrixOfCode.succ).map v, by simp, ?_⟩⟩
  rw [h'] at hWitness ⊢
  refine (satisfies_congr _ fun i hi => ?_).2 hWitness
  rw [prepend_lt_length _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem isDiophantineRel_formula_satisfiable (h : PadicSentencesDecidable) :
    IsPadicDefinable fun (c : ℕ) p _ v => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = c ∧ φ.realizePadic p v := by
  classical
  have hWitness : ComputablePred fun c : ℕ => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = c := by
    refine (pred_or (pred_comp h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (pred_comp h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.realizePadic 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = c then h.choose else .eq (.nat 0) (.nat 1),
    (ite_guard hWitness id' (const (ValuedFieldFormula.eq (.nat 0) (.nat 1)).centeredMatrixOfCode)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => ValuedFieldFormula.eq_of_encode_eq (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [ValuedFieldFormula.realizePadic, FieldTerm.eval])

noncomputable def padicEmbedding (p : ℕ) [Fact p.Prime] : AlgNumbers →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] PadicAlgCl p)

end Computable2.PadicFormulaComputability
