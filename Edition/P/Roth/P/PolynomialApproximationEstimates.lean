/- Reading edition
Defines powerVector and coefficientVector, and formulates, but does not prove, Prop
statements for an upper bound on formHeight2 (powerVector k α), expansion of
Polynomial.aeval (σ α) P over the power and coefficient vectors when the degree
is at most k, Mahler measure coefficient bounds, an evaluation bound in terms of distance
to a root, an embedding height bound, and a lower bound on the distance between distinct
roots of a nonzero integer polynomial. It also defines rootApproximationConstant as an
arithmetic expression in an arbitrary parameter A.
Warning: rootApproximationConstant is not shown here to be a constant in any root
approximation estimate.
-/

module
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def powerVector {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def coefficientVector (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def PowerVectorHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), formHeight2 (powerVector k α) ≤ k * formHeight2 ![α]

def PolynomialEvaluationExpansion : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (powerVector k α j) * (coefficientVector k P j : ℂ)

def MahlerCoefficientBounds : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      intSupNorm (coefficientVector k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def EvaluationBoundNearRoot : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def EmbeddingHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 ![α])

def MahlerRootSeparationBound : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def rootApproximationConstant (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end ArithmeticCore.Roth2.Subspace2
