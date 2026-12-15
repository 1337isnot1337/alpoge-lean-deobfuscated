/- Reading edition
Defines semicomputably witnessed properties, rings with computable enumerations into the
algebraic closure of ℚ, term and formula definability over parameter fields, and codes for
multivariate polynomial families.
-/

import P.AdditionalResults.M.ModelCompletenessAndEnumerableValidity
import P.AdditionalResults.C.ConstructibleConditionsOverAlgClosedFields

namespace Computable2

open Computable2.K MvPolynomial

abbrev AlgebraicIntegers : Type := integralClosure ℤ AlgNumbers

def HasREWitness {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem HasREWitness.exists_of (h : HasREWitness d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem HasREWitness.mono (h : HasREWitness d P) (k : ∀ b, P b → Q b) : HasREWitness d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem HasREWitness.withTensor (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : HasREWitness d P :=
  ⟨_, h, k, fun _ => id⟩

theorem HasREWitness.val (a : α) (h : P (d a)) : HasREWitness d P :=
  ⟨(· = a), (tailComplementSum.pred_eq Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable AlgNumbers]

class ComputablyEnumerable (R : Type) [CommRing R] [Algebra R AlgNumbers] where
  genSeq : ℕ → R
  surj : Function.Surjective genSeq
  comp : Computable fun n => algebraMap R AlgNumbers (genSeq n)
  inj : Function.Injective (algebraMap R AlgNumbers)

export ComputablyEnumerable (genSeq)

noncomputable instance : ComputablyEnumerable AlgNumbers where
  genSeq n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]

def assignment2 {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (genSeq (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def ExplicitRepresentation (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → FieldTerm, Computable (fun a => (t a).centeredMatrixOfCode) ∧ ∀ a i v, F a i v = (t a).eval (assignment2 (e i) v)

def IsFormulaDefinable (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → ValuedFieldFormula, Computable (fun a => (φ a).centeredMatrixOfCode) ∧
    ∀ a i v, P a i v ↔ (φ a).realize3 ∅ ∅ (assignment2 (e i) v)

def IsUniformlyComputable2 (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, ExplicitRepresentation e fun a i v => F a i fun k => v (n k)

def IsUniformlyDefinable (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, IsFormulaDefinable e fun a i v => P a i fun k => v (n k)

end

abbrev FieldInequalityAt {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev IsComputablyDefinable2 {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  IsUniformlyDefinable (Ω := fun _ => Ω) (FieldInequalityAt e) fun (_ : Unit) _ x => Z x

variable (R) in
structure AlgClosedExtension : Type 1 where
  Ω : Type
  [exists_bounded_degree_torsion_field : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] AlgClosedExtension.exists_bounded_degree_torsion_field AlgClosedExtension.cl

abbrev PolyCode : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def varOrOne (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def polyOfList (m : PolyCode) : MvPolynomial σ R :=
  (m.map fun t => C (genSeq t.2) * (t.1.map (varOrOne R σ)).prod).sum

open Classical in
noncomputable def decodePolys (L : List PolyCode) : Finset (MvPolynomial σ R) := (L.map (polyOfList R σ)).toFinset

variable {R σ}

def IsComputableFamily {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List PolyCode, Computable L ∧ ∀ a, S a = decodePolys R σ (L a)

end Computable2
