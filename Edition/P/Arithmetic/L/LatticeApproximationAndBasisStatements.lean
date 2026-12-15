/- Reading edition
Defines the absence of short dual relations modulo U for an integer lattice and states
approximation, bounded full-rank basis and scaled-basis existence results, with
implications between them.
-/

module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped BigOperators
namespace ArithmeticCore.UniformSelection.Core

def IsBoxDense {ι : Type} [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ) : Prop :=
  ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → (∀ v ∈ Λ, (U : ℤ) ∣ ∑ i, μ i * v i) → μ = 0

def LatticeDualEstimate : Prop :=
  ∀ (ι : Type) [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B → (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) →
    IsBoxDense Λ U B → ∀ c : ι → ℝ, ∃ v ∈ Λ, ∀ i, |(v i : ℝ) - U * c i| ≤ U * (√(Fintype.card ι / B) / 2)

def latticeIndependence : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B →
    (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) → IsBoxDense Λ U B →
    ∃ v : ι → ι → ℤ, (∀ b, v b ∈ Λ) ∧ (Matrix.of v).det ≠ 0 ∧
      ∀ b i, |(v b i : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))

def IntegerBoxStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → ℤ) (U B : ℕ), 0 < B → B * ∑ i, |y i| < U →
    (∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) →
    ∃ (t : ι → ℕ) (w : ι → ι → ℤ), (∀ b, t b < U) ∧ (Matrix.of fun b i => t b * y i + U * w b i).det ≠ 0 ∧
      (∀ b i, |((t b * y i + U * w b i : ℤ) : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))) ∧
      ∀ b i, |w b i| ≤ |y i| + (Fintype.card ι + 1) ^ 2

def LatticeIndependenceOfDual : Prop := LatticeDualEstimate → latticeIndependence
def basisImpliesScaledBasis : Prop := latticeIndependence → IntegerBoxStatement

end ArithmeticCore.UniformSelection.Core
