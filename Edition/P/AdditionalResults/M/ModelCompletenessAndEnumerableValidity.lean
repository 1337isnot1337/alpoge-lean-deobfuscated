/- Reading edition
Constructs a countermodel from any truth assignment satisfying the propositional clause
encoding, proves that semantic consequence from computable first-order axiom families is
recursively enumerable, and exports syntax decidability and validity enumerability.
-/

import P.AdditionalResults.S.SoundnessOfPropositionalClauseEncoding

namespace Computable2.Completeness2

set_option linter.unusedSimpArgs false in
theorem exists_model_of_satisfiable {bound29 : ℕ → ValuedFieldFormula} {φ : ValuedFieldFormula} {τ : U → Prop}
    (h : ∀ k, IsAxiomClause (fun n => (bound29 n).centeredMatrixOfCode) φ.centeredMatrixOfCode k → realizePadic τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (bound29 n).realize3 P O v) ∧
      ¬ φ.realize3 P O fun _ => 0 := by
  have : Nonempty FieldTerm := ⟨.nat 0⟩
  have : Nonempty ValuedFieldFormula := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := forall_clauses_iff.1 h
  simp only [fieldClauses, termAtomClauses, formulaClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      satisfies_cons, sat_empty_clause, sat_unit_clause, sat_pair_clause, hK6, encode_nat3, encode_add, encode_mul, encode_neg, encode_inv, encode_eq, encode_base, encode_int, encode_not, encode_and, encode_ex, encode_reindex, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, hDualBound, c1, c2, hFinBranch, slotLabels, widthFactor, hPowerLower, r1, r2, hImageEq, evalFour, hRAux, hGrowth, hCoordEq, hThetaEstimate, hAuxBound, hDerivedEq⟩ := h1
  obtain ⟨t1, t2, hAdSumZero, hZilberPink, hAllStatements, hBothFinite, hIntegrality, hScaledLe, hTagCapacity, hFirstCard, hFirstCost, hFirstSize, hFirstBound⟩ := h2
  obtain ⟨g1, g2, hComp, hArithInvariance, hUniformizer, hLocalIntegral, hDestabilizing, hSubfoliation, hDegreeLog⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, hDualBound _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => hFinBranch _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => slotLabels _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (hImageEq a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (evalFour a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (hRAux a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (hGrowth a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (hCoordEq a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 hThetaEstimate)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (hAuxBound a b c))
    ⟨ι Z, ι E, fun h => hDerivedEq ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (witnessCode 0 (FieldTerm.nat n).centeredMatrixOfCode e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (hAdSumZero n e)
  have ht : ∀ (s : FieldTerm) e, ι (witnessCode 0 s.centeredMatrixOfCode e) = s.eval (assignment2 ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [FieldTerm.eval, ← ha, ← hb]
      exact (q _ _).2 (hZilberPink a b e)
    | mul a b ha hb =>
      rw [FieldTerm.eval, ← ha, ← hb]
      exact (q _ _).2 (hAllStatements a b e)
    | neg a ha =>
      rw [FieldTerm.eval, ← ha]
      exact (q _ _).2 (hBothFinite a e)
    | inv a ha =>
      rw [FieldTerm.eval, ← ha]
      exact (q _ _).2 (hIntegrality a e)
  let P : Set Ω := ι '' {x | τ (baseAtom x)}
  let O : Set Ω := ι '' {x | τ (intAtom x)}
  have p : ∀ x, ι x ∈ P ↔ τ (baseAtom x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => widthFactor y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (intAtom x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => hPowerLower y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : ValuedFieldFormula) e, τ (ψ.centeredMatrixOfCode, e) ↔ ψ.realize3 P O (assignment2 ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [ValuedFieldFormula.realize3, ← ht, ← ht, q]
      exact ⟨hScaledLe a b e, hTagCapacity a b e⟩
    | base a =>
      intro e
      rw [ValuedFieldFormula.realize3, ← ht, p]
      exact ⟨hFirstCard a e, hFirstCost a e⟩
    | int a =>
      intro e
      rw [ValuedFieldFormula.realize3, ← ht, o]
      exact ⟨hFirstSize a e, hFirstBound a e⟩
    | not a ha =>
      intro e
      rw [ValuedFieldFormula.realize3, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [ValuedFieldFormula.realize3, ← ha, ← hb]
      exact ⟨fun h => ⟨hComp a b e h, hArithInvariance a b e h⟩, fun h => hUniformizer a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, env_eval_cons ι _ e ▸ (ha _).1 (hDestabilizing a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact hLocalIntegral a x e ((ha (x :: e.1, e.2)).2 (env_eval_cons ι x e ▸ hx))
    | reindex2 l a ha =>
      intro e
      rw [ValuedFieldFormula.realize3, ← env_eval_reindex, ← ha]
      exact ⟨hSubfoliation a l e, hDegreeLog a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (formula_eval_congr_le_code _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((bound29 n).centeredMatrixOfCode + 1)).map u, 0)))
  rw [assignment2, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {bound29 : ℕ × ℕ → ValuedFieldFormula} (h : Computable fun x => (bound29 x).centeredMatrixOfCode) :
    REPred fun x : ℕ × ℕ => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (bound29 (x.1, n)).realize3 P O v) → φ.realize3 P O fun _ => 0 := by
  refine (ComputableAlg.rePred_and (tailComplementSum.pred_comp computablePred_is_formula_code Computable.snd).to_re (re_pred_unsat_clauses
    (C := fun x : ℕ × ℕ => IsAxiomClause (fun n => (bound29 (x.1, n)).centeredMatrixOfCode) x.2) (clause_set_re h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := exists_model_of_satisfiable h2
    exact h4 (h1 Ω P O h3)

end Computable2.Completeness2

namespace Computable2

theorem computablePred_formula_code : ComputablePred fun c : ℕ => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = c := by
  exact Completeness2.computablePred_is_formula_code

theorem encode_injective2 : Function.Injective ValuedFieldFormula.centeredMatrixOfCode := by
  exact fun _ _ => ValuedFieldFormula.eq_of_encode_eq

theorem re_pred_semantic_consequence {bound29 : ℕ × ℕ → ValuedFieldFormula} (h : Computable fun x => (bound29 x).centeredMatrixOfCode) :
    REPred fun x : ℕ × ℕ => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (bound29 (x.1, n)).realize3 P O v) → φ.realize3 P O fun _ => 0 := by
  exact Completeness2.valid h

end Computable2
