/- Reading edition
Proves injectivity and an environment-entry strict upper bound for constant codes,
recursively constructs a witness interpretation into a field model, and derives soundness
of the propositional clause encoding.
-/

import P.AdditionalResults.P.PropositionalClauseEncodingForFirstOrder
import P.AdditionalResults.P.PadicTermDefinability

namespace Computable2.Completeness2

theorem witnessCode_injective {b t b' t' : ℕ} {e e' : Environment} (h : witnessCode b t e = witnessCode b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [witnessCode, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem env_getD_lt_const_code (b t : ℕ) (e : Environment) (i : ℕ) : e.1.getD i e.2 < witnessCode b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((PadicFormulaComputability.getD_le_encode e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem exists_henkin_witnesses : ∃ ι : ℕ → Ω, (∀ (s : FieldTerm) e, ι (witnessCode 0 s.centeredMatrixOfCode e) = s.eval (assignment2 ι e)) ∧
    ∀ (φ : ValuedFieldFormula) e, (∃ x, φ.realize3 P O fun i => Nat.casesOn i x (assignment2 ι e)) →
      φ.realize3 P O fun i => Nat.casesOn i (ι (witnessCode 1 φ.centeredMatrixOfCode e)) (assignment2 ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := exists_strong_rec (X := Ω) (fun n f =>
    if h : ∃ y : FieldTerm × Environment, n = witnessCode 0 y.1.centeredMatrixOfCode y.2 then h.choose.1.eval (assignment2 f h.choose.2) else
    if h : ∃ y : ValuedFieldFormula × Environment, n = witnessCode 1 y.1.centeredMatrixOfCode y.2 then Classical.epsilon fun x =>
      h.choose.1.realize3 P O fun i => Nat.casesOn i x (assignment2 f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = witnessCode b t e → assignment2 f e = assignment2 g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ env_getD_lt_const_code b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : FieldTerm × Environment, witnessCode 0 s.centeredMatrixOfCode e = witnessCode 0 y.1.centeredMatrixOfCode y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := witnessCode_injective h1.choose_spec
    rw [h, dif_pos h1, ← b, ← FieldTerm.eq_of_encode_eq a]
  · have h1 : ∃ y : ValuedFieldFormula × Environment, witnessCode 1 φ.centeredMatrixOfCode e = witnessCode 1 y.1.centeredMatrixOfCode y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := witnessCode_injective h1.choose_spec
    rw [h (witnessCode 1 φ.centeredMatrixOfCode e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (witnessCode_injective h2).1, dif_pos h1, ← b,
      ← ValuedFieldFormula.eq_of_encode_eq a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {bound29 : ℕ → ValuedFieldFormula} {φ : ValuedFieldFormula} (h1 : ∀ n v, (bound29 n).realize3 P O v)
    (h2 : ¬ φ.realize3 P O fun _ => 0) :
    ∃ τ, ∀ k, IsAxiomClause (fun n => (bound29 n).centeredMatrixOfCode) φ.centeredMatrixOfCode k → realizePadic τ k := by
  obtain ⟨ι, a, b⟩ := exists_henkin_witnesses P O
  let τ : U → Prop := fun u => ∃ ψ : ValuedFieldFormula, ψ.centeredMatrixOfCode = u.1 ∧ ψ.realize3 P O (assignment2 ι u.2)
  have t : ∀ (ψ : ValuedFieldFormula) e, τ (ψ.centeredMatrixOfCode, e) ↔ ψ.realize3 P O (assignment2 ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => ValuedFieldFormula.eq_of_encode_eq h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (baseAtom x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (intAtom x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have hIotaInv : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have hIotaZero : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have hIotaOne : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, forall_clauses_iff.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [fieldClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      satisfies_cons, sat_empty_clause, sat_unit_clause, sat_pair_clause, hK6, encode_nat3, encode_add, encode_mul, encode_neg, encode_inv, encode_eq, encode_base, encode_int, encode_not, encode_and, encode_ex, encode_reindex, q, p, o, a1, a2, a3, hIotaInv, hIotaZero, hIotaOne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [termAtomClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      satisfies_cons, sat_empty_clause, sat_unit_clause, sat_pair_clause, hK6, encode_nat3, encode_add, encode_mul, encode_neg, encode_inv, encode_eq, encode_base, encode_int, encode_not, encode_and, encode_ex, encode_reindex, q, p, o, a1, a2, a3, hIotaInv, hIotaZero, hIotaOne, a, t,
      FieldTerm.eval, ValuedFieldFormula.realize3]
    simp [assignment2]
  · simp only [formulaClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      satisfies_cons, sat_empty_clause, sat_unit_clause, sat_pair_clause, hK6, encode_nat3, encode_add, encode_mul, encode_neg, encode_inv, encode_eq, encode_base, encode_int, encode_not, encode_and, encode_ex, encode_reindex, t, ValuedFieldFormula.realize3, env_eval_cons, env_eval_reindex]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : assignment2 ι ([], Z) = fun _ => 0 := funext fun _ => hIotaZero
    rwa [t, this] at h

end Computable2.Completeness2
