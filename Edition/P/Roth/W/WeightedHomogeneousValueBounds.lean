/- Reading edition
States effective, per form and computable lower bounds for weighted homogeneous
binary form values, with specializations to ordinary forms, Dyson approximation and
Mordell differences. It also states cubic syzygy and cubic root approximation bounds.
The only proof is the binary cubic covariant syzygy. Warning: the `iso` field of
`WeightedFormHypotheses` states weighted homogeneity, not an isomorphism.
-/

import Mathlib

section

noncomputable section
namespace ArithmeticCore.WeightedFormValues
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def evalBinaryPoly (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def binaryPolyCoeffL1Norm (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def weightedPointHeight (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def weightedDysonLoss (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure WeightedFormHypotheses (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  weightsCoprime : Nat.Coprime a b
  weightSumLtDegree : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  squarefreeOverRat : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  unitWeightsOrNoCoordinateFactor : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def WeightedValueLowerBound (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, evalBinaryPoly Φ x y ≠ 0 → C0 + C1 * Real.log (binaryPolyCoeffL1Norm Φ) ≤ Real.log (weightedPointHeight a b x y) →
    weightedPointHeight a b x y ^ ((δ : ℝ) - weightedDysonLoss a b δ - β) < |(evalBinaryPoly Φ x y : ℝ)|

def EffectiveWeightedValueBound : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - weightedDysonLoss a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ → WeightedValueLowerBound a b δ β C0 C1 Φ

def PerFormWeightedValueBound : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - weightedDysonLoss a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ → ∃ C0 : ℝ, WeightedValueLowerBound a b δ β C0 0 Φ

def ComputableWeightedValueBound : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - weightedDysonLoss a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ →
        WeightedValueLowerBound a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def WeightedValueBoundWithConstants (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - weightedDysonLoss a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ →
    WeightedValueLowerBound a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def HomogeneousFormValueBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, evalBinaryPoly F x y ≠ 0 → C0 + C1 * Real.log (binaryPolyCoeffL1Norm F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(evalBinaryPoly F x y : ℝ)|

def EffectiveHomogeneousFormValueBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, HomogeneousFormValueBound d β C0 C1

def univariateCoeffL1Norm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def DysonApproximationBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (univariateCoeffL1Norm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def EffectiveDysonApproximation : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, DysonApproximationBound d β C0 C1

def ComputableFormAndDysonBounds : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      HomogeneousFormValueBound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      DysonApproximationBound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def FormAndDysonBoundsWithConstants (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    HomogeneousFormValueBound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ DysonApproximationBound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def MordellDifferenceBound (β H0 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → H0 ≤ weightedPointHeight 2 3 x y → weightedPointHeight 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → H0 ≤ weightedPointHeight 2 3 x y →
      weightedPointHeight 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def EffectiveMordellDifferenceBound : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ H0 : ℝ, MordellDifferenceBound β H0

def MordellDifferenceBoundWithThresholds (H0 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → MordellDifferenceBound (1 / ((n : ℝ) + 1)) (H0 n)

def evalBinaryCubic (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def binaryCubicDiscriminant (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def binaryCubicHessian (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def binaryCubicJacobianCovariant (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem binaryCubic_covariant_syzygy (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * binaryCubicHessian c x y ^ 3 - binaryCubicJacobianCovariant c x y ^ 2 = 27 * binaryCubicDiscriminant c * evalBinaryCubic c x y ^ 2 := by
  unfold binaryCubicHessian binaryCubicJacobianCovariant binaryCubicDiscriminant evalBinaryCubic; ring

def cubicApproximationExponent (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def CubicSyzygyValueBound (β H0 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), binaryCubicDiscriminant c ≠ 0 → evalBinaryCubic c x y ≠ 0 → H0 ≤ weightedPointHeight 2 3 (binaryCubicHessian c x y) (binaryCubicJacobianCovariant c x y) →
    weightedPointHeight 2 3 (binaryCubicHessian c x y) (binaryCubicJacobianCovariant c x y) ^ (6 - 2 * cubicApproximationExponent β) < 27 * |(binaryCubicDiscriminant c : ℝ)| * (evalBinaryCubic c x y : ℝ) ^ 2

def EffectiveCubicSyzygyValueBound : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ H0 : ℝ, CubicSyzygyValueBound β H0

def binaryCubicCoeffMax (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def CubicRootApproximationBound (β H0 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → evalBinaryCubic c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * binaryCubicCoeffMax c * max 1 H0 ≤ y →
      (2 * binaryCubicCoeffMax c * y) ^ (-cubicApproximationExponent β) / 150 < |α - x / y|

def EffectiveCubicRootApproximation : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ H0 : ℝ, CubicRootApproximationBound β H0

def CubicBoundsWithThresholds (H0 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    CubicSyzygyValueBound (1 / ((n : ℝ) + 1)) (H0 n) ∧ CubicRootApproximationBound (1 / ((n : ℝ) + 1)) (H0 n)

def AllEffectiveValueStatements : Prop := EffectiveWeightedValueBound ∧ PerFormWeightedValueBound ∧ EffectiveHomogeneousFormValueBound ∧ EffectiveDysonApproximation ∧ EffectiveMordellDifferenceBound ∧ EffectiveCubicSyzygyValueBound ∧ EffectiveCubicRootApproximation
def AllComputableValueStatements : Prop := ComputableWeightedValueBound ∧ ComputableFormAndDysonBounds

end ArithmeticCore.WeightedFormValues
