/- Reading edition
Defines field-uniform predicates and polynomial families cut out by bounded integer
polynomial systems, records their closure-property interfaces, and states height bounds
for algebraic solutions and number-field descent.
-/

import P.AdditionalResults.S.SupplementaryAlgebraicEstimateInputs
import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
import P.AdditionalResults.H.HeightsAndPlaceMeasuresOverQBar
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.C
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth
open ArithmeticBackground (Qbar)
open BoundContext (algebraicTupleLogHeight)
open Fintype (card)
noncomputable section

abbrev FieldPredicate2 (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev PolynomialFamilyOverFields (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def Definable3 {γ : Type} (g : ℕ) (P : FieldPredicate2 γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, Bounded2 g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ HasCommonZeroAt Y c
def Place2 {γ τ : Type} (g : ℕ) (p : PolynomialFamilyOverFields γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, Bounded2 g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def polynomialFromCoefficients {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • SupplementaryConditions.combinedGeneratorSystem Ω N e μ

structure PolyFamilyClosureProperties : Prop where
  mono : ∀ {γ τ g g'} {p : PolynomialFamilyOverFields γ τ}, g ≤ g' → Place2 g p → Place2 g' p
  var : ∀ {γ τ} (t : τ), Place2 (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), Place2 (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, Place2 (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : PolynomialFamilyOverFields γ τ}, Place2 g p → Place2 g q → Place2 (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : PolynomialFamilyOverFields γ τ}, Place2 g p → Place2 g' q → Place2 (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : PolynomialFamilyOverFields γ τ} (k : ℕ), Place2 g p → Place2 (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → PolynomialFamilyOverFields γ τ}, (∀ i, Place2 g (p i)) → Place2 (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → PolynomialFamilyOverFields γ τ}, (∀ i j, Place2 g (p i j)) →
    Place2 (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : PolynomialFamilyOverFields γ τ} {q : τ → PolynomialFamilyOverFields γ τ'}, Place2 g p → (∀ t, Place2 g' (q t)) →
    Place2 (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  place_polynomialFromCoefficients : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), Place2 ((e + 2) ^ (N + 2)) fun _ _ c => polynomialFromCoefficients (c ∘ j)
structure DefinabilityClosure2 : Prop where
  mono : ∀ {γ g g'} {P : FieldPredicate2 γ}, g ≤ g' → Definable3 g P → Definable3 g' P
  iff : ∀ {γ g} {P Q : FieldPredicate2 γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → Definable3 g P → Definable3 g Q
  zero : ∀ {γ τ g} {p : PolynomialFamilyOverFields γ τ}, Place2 g p → Definable3 g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : PolynomialFamilyOverFields γ τ}, Place2 g p → Definable3 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : FieldPredicate2 γ}, Definable3 g P → Definable3 g' Q → Definable3 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → FieldPredicate2 γ}, (∀ i, Definable3 g (P i)) → Definable3 (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : FieldPredicate2 (γ ⊕ ι)}, Definable3 g P → Definable3 (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  reindex2 : ∀ {γ γ' g} {P : FieldPredicate2 γ} (j : γ → γ'), Definable3 g P → Definable3 g fun Ω _ c => P Ω (c ∘ j)
def BoundedDefinableSolutions : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : FieldPredicate2 (Option γ)) (c : γ → Qbar) (H : ℝ), card γ ≤ g → Definable3 g P → 1 ≤ H →
  (∀ j, algebraicTupleLogHeight ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra Qbar Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap Qbar Ω (c j)) → IsAlgebraic Qbar a) →
  ∃ s : Finset Qbar, s.card ≤ T 6 g ∧ (∀ a ∈ s, algebraicTupleLogHeight ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P Qbar (fun o => o.elim a c) → a ∈ s
def BoundedHeightRepresentatives : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : FieldPredicate2 (γ ⊕ ι)) (E : FieldPredicate2 (ι ⊕ ι)) (c : γ → Qbar) (H : ℝ),
  card γ + card ι ≤ g → Definable3 g P → Definable3 g E → 1 ≤ H → (∀ j, algebraicTupleLogHeight ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra Qbar Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap Qbar Ω ∘ c) x) →
    ∃ y : ι → Qbar, E Ω (Sum.elim x (algebraMap Qbar Ω ∘ y))) →
  ∀ x, P Qbar (Sum.elim c x) → ∃ y, E Qbar (Sum.elim x y) ∧ ∀ i, algebraicTupleLogHeight ![1, y i] ≤ (T 20 g : ℕ) * H
def NumberFieldDescent : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : FieldPredicate2 (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* Qbar) (x : ι → Qbar), card ι ≤ g → Definable3 g P → P Qbar (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end SupplementaryConsequences.C
