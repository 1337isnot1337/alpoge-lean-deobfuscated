/- Reading edition
Defines function field places, divisors, Riemann–Roch spaces, genus, canonical divisor
criteria, and morphisms with their ramification indices, divisor maps, and norms.
-/

module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class hasGraphSizeBound : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def Place2 := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev Divisor3 := Place2 k F →₀ ℤ

variable {k F}

def Place2.ord2 (P : Place2 k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev point2 (P : Place2 k F) : Divisor3 k F := Finsupp.single P 1

open Classical in
def Place2.ev (P : Place2 k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def Place2.u (P : Place2 k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def principalDivisorOfFunction (f : F) : Divisor3 k F :=
  if h : (Function.support fun P : Place2 k F => P.ord2 f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def principalDivisors : Submodule ℤ (Divisor3 k F) := .span ℤ (Set.range (principalDivisorOfFunction k : F → Divisor3 k F))

def boundedAdeleSpace (D : Divisor3 k F) : Submodule k (Place2 k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def combinedStageValue (D : Divisor3 k F) : Submodule k F := (boundedAdeleSpace D).comap (LinearMap.pi fun _ => LinearMap.id)

def divisorSpaceDimension (D : Divisor3 k F) : ℕ := finrank k (combinedStageValue D)

variable (k F) in
def Genus2 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Divisor3 k F, N ≤ D.degree → (divisorSpaceDimension D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def genus2 : ℕ := if h : ∃ g, Genus2 k F g then h.choose else 0

structure IsDifferentialWithDivisor (ω : (Place2 k F → F) →ₗ[k] k) (W : Divisor3 k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : Divisor3 k F, (∀ α ∈ boundedAdeleSpace D, ω α = 0) ↔ D ≤ W

def IsCanonicalDivisor (W : Divisor3 k F) : Prop :=
  ∀ D : Divisor3 k F, (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1 + divisorSpaceDimension (W - D)

def IsDerivationDivisor (d : Derivation k F F) (W : Divisor3 k F) : Prop := ∀ P : Place2 k F, W P = -P.ord2 (d P.u)

end

@[ext] structure FunctionFieldMorphism (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def FunctionFieldMorphism.comp (n : FunctionFieldMorphism k' E k'' G) (m : FunctionFieldMorphism k F k' E) : FunctionFieldMorphism k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (FunctionFieldMorphism k F k F) where
  mul := FunctionFieldMorphism.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def FunctionFieldMorphism.baseChange3 {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : FunctionFieldMorphism k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def FunctionFieldMorphism.indexWeight (m : FunctionFieldMorphism k F k' E) : ℕ := finrank m.φ.fieldRange E

def FunctionFieldMorphism.Over (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) (P : Place2 k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def FunctionFieldMorphism.upper_companion [Nonempty (Place2 k F)] (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) : Place2 k F :=
  Classical.epsilon (m.Over Q)

def FunctionFieldMorphism.e [Nonempty (Place2 k F)] (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) : ℤ := Q.ord2 (m.φ (m.upper_companion Q).u)

def FunctionFieldMorphism.IsUnramified2 [Nonempty (Place2 k F)] (m : FunctionFieldMorphism k F k' E) : Prop := ∀ Q, m.e Q = 1

def FunctionFieldMorphism.push [Nonempty (Place2 k F)] (m : FunctionFieldMorphism k F k' E) : Divisor3 k' E →ₗ[ℤ] Divisor3 k F :=
  Finsupp.lmapDomain ℤ ℤ m.upper_companion

def FunctionFieldMorphism.pull [Nonempty (Place2 k F)] (m : FunctionFieldMorphism k F k' E) : Divisor3 k F →ₗ[ℤ] Divisor3 k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.upper_companion Q = P), m.e Q • point2 Q

def FunctionFieldMorphism.digitIndex (m : FunctionFieldMorphism k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end coordinateData.V

end
