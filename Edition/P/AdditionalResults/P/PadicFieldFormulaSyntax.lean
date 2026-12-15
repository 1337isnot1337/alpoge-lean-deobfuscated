/- Reading edition
Defines encoded terms and first-order formulas over algebraic closures of p-adic fields,
their evaluation and satisfaction, effective embeddings of algebraic numbers, and
uniformly computable definability of relations.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic

open Height Polynomial

inductive FieldTerm
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : FieldTerm)
  | mul (a b : FieldTerm)
  | neg (a : FieldTerm)
  | inv (a : FieldTerm)

inductive ValuedFieldFormula
  | eq (a b : FieldTerm)
  | base (a : FieldTerm)
  | int (a : FieldTerm)
  | not (φ : ValuedFieldFormula)
  | and (φ ψ : ValuedFieldFormula)
  | ex (φ : ValuedFieldFormula)
  | reindex2 (l : List ℕ) (φ : ValuedFieldFormula)

def FieldTerm.centeredMatrixOfCode : FieldTerm → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | mul a b => Nat.pair 3 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | neg a => Nat.pair 4 a.centeredMatrixOfCode
  | inv a => Nat.pair 5 a.centeredMatrixOfCode

def ValuedFieldFormula.centeredMatrixOfCode : ValuedFieldFormula → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | base a => Nat.pair 1 a.centeredMatrixOfCode
  | int a => Nat.pair 2 a.centeredMatrixOfCode
  | not φ => Nat.pair 3 φ.centeredMatrixOfCode
  | and φ ψ => Nat.pair 4 (Nat.pair φ.centeredMatrixOfCode ψ.centeredMatrixOfCode)
  | ex φ => Nat.pair 5 φ.centeredMatrixOfCode
  | reindex2 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.centeredMatrixOfCode)

def FieldTerm.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : FieldTerm → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def ValuedFieldFormula.realizePadic (p : ℕ) [Fact p.Prime] : ValuedFieldFormula → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.realizePadic p v
  | and φ ψ, v => φ.realizePadic p v ∧ ψ.realizePadic p v
  | ex φ, v => ∃ x, φ.realizePadic p fun i => Nat.casesOn i x v
  | reindex2 l φ, v => φ.realizePadic p fun i => v (l.getD i 0)

abbrev PadicEmbeddings := ∀ (p : ℕ) [Fact p.Prime], AlgNumbers →+* PadicAlgCl p

structure Vojta [Primcodable AlgNumbers] (e : PadicEmbeddings) : Prop where
  add : Computable₂ fun a b : AlgNumbers => a + b
  mul : Computable₂ fun a b : AlgNumbers => a * b
  conj : ComputablePred fun x : List AlgNumbers × List AlgNumbers => ∃ g : RingAut AlgNumbers, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgNumbers), ActsByResiduePower (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : ValuedFieldFormula),
    φ.centeredMatrixOfCode = x.1.2 ∧ φ.realizePadic x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def boundedPolynomialRoots2 (b : ℕ) : Set AlgNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def ComputablyDefinable {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → ValuedFieldFormula, Computable (fun a => (φ a).centeredMatrixOfCode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).realizePadic p v

end AbelianVarietyArithmetic
