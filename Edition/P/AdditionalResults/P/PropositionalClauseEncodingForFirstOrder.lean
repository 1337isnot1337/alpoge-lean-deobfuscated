/- Reading edition
Encodes field axioms, term evaluation, atomic predicates, and first-order connectives with
witness terms into propositional clauses over coded environments, proves computability and
recursive enumerability of the clause set, and establishes clause and environment
evaluation lemmas.
-/

import P.AdditionalResults.S.SyntaxCodeDecidabilityAndClauseCompactness

namespace Computable2.Completeness2

open tailComplementSum ComputableAlg

abbrev Environment := List ℕ × ℕ
abbrev U := ℕ × Environment

def witnessCode (b t : ℕ) (e : Environment) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := witnessCode 0 (FieldTerm.add (.var 0) (.var 1)).centeredMatrixOfCode ([a, b], 0)
def M (a b : ℕ) : ℕ := witnessCode 0 (FieldTerm.mul (.var 0) (.var 1)).centeredMatrixOfCode ([a, b], 0)
def N (a : ℕ) : ℕ := witnessCode 0 (FieldTerm.neg (.var 0)).centeredMatrixOfCode ([a], 0)
def I (a : ℕ) : ℕ := witnessCode 0 (FieldTerm.inv (.var 0)).centeredMatrixOfCode ([a], 0)
def Z : ℕ := witnessCode 0 (FieldTerm.nat 0).centeredMatrixOfCode ([], 0)
def E : ℕ := witnessCode 0 (FieldTerm.nat 1).centeredMatrixOfCode ([], 0)
def Q (a b : ℕ) : U := ((ValuedFieldFormula.eq (.var 0) (.var 1)).centeredMatrixOfCode, [a, b], 0)
def baseAtom (a : ℕ) : U := ((ValuedFieldFormula.base (.var 0)).centeredMatrixOfCode, [a], 0)
def intAtom (a : ℕ) : U := ((ValuedFieldFormula.int (.var 0)).centeredMatrixOfCode, [a], 0)
def varCode (i : ℕ) : ℕ := Nat.pair 0 i
def natCode (i : ℕ) : ℕ := Nat.pair 1 i

def fieldClauses (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, baseAtom x], [baseAtom y]),
    ([Q x y, intAtom x], [intAtom y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def termAtomClauses (s t x : ℕ) (e : Environment) : List (List U × List U) :=
  [([], [Q (witnessCode 0 (varCode x) e) (e.1.getD x e.2)]),
    ([], [Q (witnessCode 0 (natCode 0) e) Z]),
    ([], [Q (witnessCode 0 (natCode (x + 1)) e) (A (witnessCode 0 (natCode x) e) E)]),
    ([], [Q (witnessCode 0 (Nat.pair 2 (Nat.pair s t)) e) (A (witnessCode 0 s e) (witnessCode 0 t e))]),
    ([], [Q (witnessCode 0 (Nat.pair 3 (Nat.pair s t)) e) (M (witnessCode 0 s e) (witnessCode 0 t e))]),
    ([], [Q (witnessCode 0 (Nat.pair 4 s) e) (N (witnessCode 0 s e))]),
    ([], [Q (witnessCode 0 (Nat.pair 5 s) e) (I (witnessCode 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (witnessCode 0 s e) (witnessCode 0 t e)]),
    ([Q (witnessCode 0 s e) (witnessCode 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [baseAtom (witnessCode 0 s e)]),
    ([baseAtom (witnessCode 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [intAtom (witnessCode 0 s e)]),
    ([intAtom (witnessCode 0 s e)], [(Nat.pair 2 s, e)])]

def formulaClauses (φ ψ x : ℕ) (l : List ℕ) (e : Environment) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, witnessCode 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → Environment}

@[fun_prop] theorem computable_const_code (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => witnessCode (f a) (g a) (e a) := by unfold witnessCode; fun_prop
@[fun_prop] theorem computable_add_code (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computable_mul_code (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem computable_comp2_2 (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computable_neg_code (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computable_inv_code (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computable_base_atom (hf : Computable f) : Computable fun a => baseAtom (f a) := by
  unfold baseAtom; fun_prop
@[fun_prop] theorem computable_int_atom (hf : Computable f) : Computable fun a => intAtom (f a) := by
  unfold intAtom; fun_prop
@[fun_prop] theorem computable_var_code (hf : Computable f) : Computable fun a => varCode (f a) := by
  unfold varCode; fun_prop
@[fun_prop] theorem computable_nat_code (hf : Computable f) : Computable fun a => natCode (f a) := by
  unfold natCode; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_field_clauses {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => fieldClauses (f a) (g a) (k a) (r a) := by
  unfold fieldClauses; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_term_atom_clauses (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => termAtomClauses (f a) (g a) (k a) (e a) := by
  unfold termAtomClauses; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_formula_clauses {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => formulaClauses (f a) (g a) (k a) (l a) (e a) := by
  unfold formulaClauses; fun_prop (config := { maxSteps := 1000000 })

end

def IsAxiomClause (bound29 : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ fieldClauses y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × Environment, (∃ s : FieldTerm, s.centeredMatrixOfCode = y.1.1) ∧ (∃ t : FieldTerm, t.centeredMatrixOfCode = y.1.2) ∧
    k ∈ termAtomClauses y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × Environment, (∃ s : ValuedFieldFormula, s.centeredMatrixOfCode = y.1.1) ∧ (∃ t : ValuedFieldFormula, t.centeredMatrixOfCode = y.1.2) ∧
    k ∈ formulaClauses y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × Environment, k = ([], [(bound29 y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem clause_set_re {bound29 : ℕ × ℕ → ℕ} (h : Computable bound29) :
    REPred fun x : (ℕ × ℕ) × List U × List U => IsAxiomClause (fun n => bound29 (x.1.1, n)) x.1.2 x.2 := by
  refine rePred_or (rePred_exists_of_computablePred (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ fieldClauses z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by show_map_computable))
    (rePred_or (rePred_exists_of_computablePred (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × Environment =>
      (∃ s : FieldTerm, s.centeredMatrixOfCode = z.2.1.1) ∧ (∃ t : FieldTerm, t.centeredMatrixOfCode = z.2.1.2) ∧
        z.1.2 ∈ termAtomClauses z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (pred_and (pred_comp computablePred_is_term_code (by fun_prop)) (pred_and (pred_comp computablePred_is_term_code (by fun_prop)) (by show_map_computable))))
    (rePred_or (rePred_exists_of_computablePred (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × Environment =>
      (∃ s : ValuedFieldFormula, s.centeredMatrixOfCode = z.2.1.1) ∧ (∃ t : ValuedFieldFormula, t.centeredMatrixOfCode = z.2.1.2) ∧
        z.1.2 ∈ formulaClauses z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (pred_and (pred_comp computablePred_is_formula_code (by fun_prop)) (pred_and (pred_comp computablePred_is_formula_code (by fun_prop)) (by show_map_computable))))
    (rePred_or (rePred_exists_of_computablePred (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × Environment =>
      z.1.2 = ([], [(bound29 (z.1.1.1, z.2.1), z.2.2)])) (by show_map_computable))
      (ComputablePred.to_re (by show_map_computable)))))

theorem forall_clauses_iff {τ : U → Prop} {bound29 : ℕ → ℕ} {c : ℕ} : (∀ k, IsAxiomClause bound29 c k → realizePadic τ k) ↔
    (∀ x y z w, ∀ k ∈ fieldClauses x y z w, realizePadic τ k) ∧
    (∀ (s t : FieldTerm) x e, ∀ k ∈ termAtomClauses s.centeredMatrixOfCode t.centeredMatrixOfCode x e, realizePadic τ k) ∧
    (∀ (φ ψ : ValuedFieldFormula) x l e, ∀ k ∈ formulaClauses φ.centeredMatrixOfCode ψ.centeredMatrixOfCode x l e, realizePadic τ k) ∧
    (∀ n e, τ (bound29 n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [realizePadic] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [realizePadic] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [realizePadic] using h4 _ _
    · simpa [realizePadic] using h5

section
variable (s t : FieldTerm) (φ ψ : ValuedFieldFormula) (i : ℕ) (l : List ℕ)
theorem hK6 : varCode i = (FieldTerm.var i).centeredMatrixOfCode := rfl
theorem encode_nat3 : natCode i = (FieldTerm.nat i).centeredMatrixOfCode := rfl
theorem encode_add : Nat.pair 2 (Nat.pair s.centeredMatrixOfCode t.centeredMatrixOfCode) = (FieldTerm.add s t).centeredMatrixOfCode := rfl
theorem encode_mul : Nat.pair 3 (Nat.pair s.centeredMatrixOfCode t.centeredMatrixOfCode) = (FieldTerm.mul s t).centeredMatrixOfCode := rfl
theorem encode_neg : Nat.pair 4 s.centeredMatrixOfCode = (FieldTerm.neg s).centeredMatrixOfCode := rfl
theorem encode_inv : Nat.pair 5 s.centeredMatrixOfCode = (FieldTerm.inv s).centeredMatrixOfCode := rfl
theorem encode_eq : Nat.pair 0 (Nat.pair s.centeredMatrixOfCode t.centeredMatrixOfCode) = (ValuedFieldFormula.eq s t).centeredMatrixOfCode := rfl
theorem encode_base : Nat.pair 1 s.centeredMatrixOfCode = (ValuedFieldFormula.base s).centeredMatrixOfCode := rfl
theorem encode_int : Nat.pair 2 s.centeredMatrixOfCode = (ValuedFieldFormula.int s).centeredMatrixOfCode := rfl
theorem encode_not : Nat.pair 3 φ.centeredMatrixOfCode = φ.not.centeredMatrixOfCode := rfl
theorem encode_and : Nat.pair 4 (Nat.pair φ.centeredMatrixOfCode ψ.centeredMatrixOfCode) = (φ.and ψ).centeredMatrixOfCode := rfl
theorem encode_ex : Nat.pair 5 φ.centeredMatrixOfCode = φ.ex.centeredMatrixOfCode := rfl
theorem encode_reindex : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.centeredMatrixOfCode) = (φ.reindex2 l).centeredMatrixOfCode := rfl
end

theorem satisfies_cons {τ : U → Prop} {u : U} {n p : List U} :
    realizePadic τ (u :: n, p) ↔ (τ u → realizePadic τ (n, p)) := by simp [realizePadic]

theorem sat_empty_clause {τ : U → Prop} : realizePadic τ ([], []) ↔ False := by simp [realizePadic]

theorem sat_unit_clause {τ : U → Prop} {u : U} : realizePadic τ ([], [u]) ↔ τ u := by simp [realizePadic]

theorem sat_pair_clause {τ : U → Prop} {u v : U} : realizePadic τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [realizePadic]

def assignment2 {Ω : Type} (ι : ℕ → Ω) (e : Environment) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem env_eval_cons {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : Environment) :
    assignment2 ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (assignment2 ι e) := by
  funext i
  cases i <;> rfl

theorem env_eval_reindex {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : Environment) :
    assignment2 ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => assignment2 ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end Computable2.Completeness2
