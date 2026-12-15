/- Reading edition
Defines content and primitive parts of integer vectors, lattice points on spheres of
squared radius n, weighted ℓ² mass, relation-restricted quadruple sums and a dominance
condition comparing primitive norms.
-/

module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2

variable {d : ℕ}

def squaredL2Norm (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def content2 (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def primitivePart (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / content2 x

def spherePoints (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => squaredL2Norm x = n

def sphereL2NormSq (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ spherePoints d n, ‖a x‖ ^ 2

open Classical in
def quadrupleSum (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ spherePoints d n, ∑ x₂ ∈ spherePoints d n, ∑ x₃ ∈ spherePoints d n, ∑ x₄ ∈ spherePoints d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def differentialNormSq (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def dominatesPrimitive (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ squaredL2Norm (primitivePart v) ≤ squaredL2Norm (primitivePart u) ∧
    squaredL2Norm (primitivePart w) ≤ squaredL2Norm (primitivePart u)

end ArithmeticCore.IntegralPointCounting2
