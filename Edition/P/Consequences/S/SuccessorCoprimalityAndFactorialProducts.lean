/- Reading edition
Defines the successor and coprimality language on natural numbers and formulates
implications from radical hypotheses to arithmetic definability and finiteness of
factorial decompositions.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace ArithmeticResults

open StatementData

inductive SuccessorFunctions : ℕ → Type
  | succ : SuccessorFunctions 1

inductive CoprimeRelations : ℕ → Type
  | coprime : CoprimeRelations 2

def successorCoprimeLanguage : FirstOrder.Language where
  Functions := SuccessorFunctions
  Relations := CoprimeRelations

instance natSuccessorCoprimeStructure : successorCoprimeLanguage.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, SuccessorFunctions.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, CoprimeRelations.coprime, v => Nat.Coprime (v 0) (v 1)

def ArithmeticDefinable : Prop :=
  (∅ : Set ℕ).Definable successorCoprimeLanguage {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable successorCoprimeLanguage {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def RadicalRigidityImpliesDefinability : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, abcRadical (x + i) = abcRadical (y + i)) → x = y) →
    ArithmeticDefinable

def FiniteFactorialDecompositions : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def RadicalBoundImpliesFactorialFiniteness : Prop := PolynomialValueRadicalLowerBound → FiniteFactorialDecompositions

end ArithmeticResults
