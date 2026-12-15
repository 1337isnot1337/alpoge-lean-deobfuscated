/- Reading edition
Defines when an integer 2×2 matrix is a small witness relative to a matrix mod p,
requiring positive determinant and either a trace orthogonality condition or
proportionality with determinant bounds.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped UpperHalfPlane

namespace ModularAction

def IsMobiusTransform (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def IsSmallModularWitness {p : ℕ} (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

end ModularAction
