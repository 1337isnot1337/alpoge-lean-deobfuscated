/- Reading edition
Defines normalized constraint weights and a height scale, then states separate bounds for
the initial stage, subsequent stages, and required instance size.
-/

import P.Arithmetic.W.WittBinaryFormSplittingCriterion

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

def exponentR2 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def auxiliaryLength (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def requiredInstanceSize (s m κ d q t : ℕ) : ℕ := annihilatingPolynomialDegreeBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ

def normalizedConstraintWeight (q r : ℕ) (h o A J : ℝ) (w : Constraint r → ℝ) (x : Constraint r) : ℝ :=
  if x = Constraint.denominatorVar ∨ x = Constraint.numeratorVar then (h + o) / J
  else if x = Constraint.beta then (q * h - A + o) / (r * J)
  else if x = Constraint.middleVar then (A + o) / J else w x

def heightScale2 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * numeratorPower q m + 9 * d * q) * h

def InitialStageWeightBound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : Constraint (exponentR2 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ stageWeightBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ
        (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) 0 ∧
    stageWeightBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ
        (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) 0 +
        1 / (requiredInstanceSize s m κ d q t : ℝ) ≤
      initialVanishingOrder s (auxiliaryLength s q t) m *
        (d * (numeratorPower q m * (h - o) + (1 - 2 / (exponentR2 q t : ℝ)) * A - N - o) / heightScale2 d q m h)

def PositiveStageWeightBound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : Constraint (exponentR2 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ stageWeightBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ
          (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) j ∧
      stageWeightBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ
          (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) j +
          1 / (requiredInstanceSize s m κ d q t : ℝ) ≤
        stageVanishingOrder d q s (auxiliaryLength s q t) m κ j * (d * (h - o) / heightScale2 d q m h)

def InstanceSizeBounds : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, stageVanishingOrder d q s (auxiliaryLength s q t) m κ j ≤ requiredInstanceSize s m κ d q t) ∧
    Fintype.card (Constraint (exponentR2 q t)) ≤ requiredInstanceSize s m κ d q t ∧ 5 ≤ requiredInstanceSize s m κ d q t ∧ d + 1 ≤
        requiredInstanceSize s m κ d q t ∧
    m + 1 ≤ requiredInstanceSize s m κ d q t ∧ q + (exponentR2 q t) ^ 4 + numeratorPower q m + 1 ≤ requiredInstanceSize s m κ d q t ∧
    2 ≤ exponentR2 q t ∧ 5 * s + 2 ≤ auxiliaryLength s q t ∧
    10 * d * (2 * numeratorPower q m + 9 * d * q) ≤ requiredInstanceSize s m κ d q t

end ArithmeticCore.SquarefreeHomogeneousForm
