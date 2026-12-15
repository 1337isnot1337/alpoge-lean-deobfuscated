/- Reading edition
Introduces constant trivial valuations, spaces of functions bounded by exp φ, effective
height functions, dimension bounds, specialization heights, and abstract cone pairings
with multilinear, monotone, homogeneous intersection numbers.
-/

import P.Arithmetic.H.HeightsAndSpecializationQuantifier
import P.Arithmetic.V.ValuedFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module
open scoped NNReal

def logSize {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def IsTrivialOnConstants (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def boundedSections (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, IsTrivialOnConstants F v → (v f : ℝ) ≤ Real.exp (φ v)}

def Vojta : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ boundedSections F φ}

def HasIndependentFamily (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def HasDimAtMost (S : Set M) (d : ℕ) : Prop := ∀ e, HasIndependentFamily F S e → e ≤ d

def IsAlgebraicGeneratingSet (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, IsAlgebraicGeneratingSet F A ∧ logSize id A = φ}

structure IsFiniteTranscendenceBasis {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure IsRationalFunctionBasis {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def IsSpecializationHeight (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), FunctionFieldBase L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def indexWeight {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def HasPolynomialSectionGrowth (m : ℕ) (X : Finset M) : Prop := ∀ φ d, HasIndependentFamily F (boundedSections F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  HasIndependentFamily F (boundedSections F (p • (φ + logSize id X))) (d * p ^ m)

structure IntersectionNumberAxioms {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, IsAlgebraicGeneratingSet F (A j)) → 0 < I A
  saturated_of_lift_base : ∀ A : Fin r → Finset M, (∀ j, IsAlgebraicGeneratingSet F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), IsSpecializationHeight F η ∧ 0 < γ ∧
    ∀ B, IsAlgebraicGeneratingSet F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, IsAlgebraicGeneratingSet F A → ∀ n : ℕ, HasDimAtMost F (boundedSections F (n • logSize id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, IsAlgebraicGeneratingSet F A → IsAlgebraicGeneratingSet F B → ∀ (n : ℕ) φ d, φ ≤ n • logSize id A → HasDimAtMost F (boundedSections F (φ - logSize id B)) d →
    HasDimAtMost F (boundedSections F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, IsAlgebraicGeneratingSet F A → ∃ c : ℕ, ∀ n : ℕ,
    HasIndependentFamily F (boundedSections F ((n + c) • logSize id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def point2 {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def forAllTowers (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C shiftSet : Set G)

structure AdditiveConePair : Prop where
  add_closed : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ shiftSet
  zero : 0 ∈ shiftSet
  add_mem5 : ∀ A ∈ shiftSet, ∀ B ∈ shiftSet, A + B ∈ shiftSet

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends AdditiveConePair C shiftSet where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ shiftSet → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure MultilinearMonotone {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ shiftSet) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends AdditiveConePair C shiftSet where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ shiftSet → B' - B ∈ shiftSet → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ shiftSet → Q - B ∈ shiftSet →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure Setup2 (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C shiftSet r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ shiftSet
  determinantNorm : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ shiftSet ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ shiftSet ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
