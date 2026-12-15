/- Reading edition
Defines a two-coordinate truncated counting function and formulates height conjectures,
four-point polynomial constraints and line or circle concentration statements for rational
distance sets.
-/

module
public import P.Consequences.R.RationalDistanceAndPowerValueConjectures

@[expose] public section

noncomputable section

namespace ArithmeticResults.AuxiliaryLemmas

open NumberField IsDedekindDomain Module Polynomial StatementData

def pairTruncCount {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def HeightInequalityStatement (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        pairTruncCount p q z w + C

def QuadraticPairCountConjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → HeightInequalityStatement F

def FourPointRationalLocus : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def HasNoncollinearTriple (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def FourPointRealLocus : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → HasNoncollinearTriple P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def UnitSquareRationalDistanceLocus : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def euclideanLine (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def EuclideanLineOutlierBound : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ euclideanLine a b c).Infinite → (S \ euclideanLine a b c).encard ≤ 4

def EuclideanCircleOutlierBound : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def EuclideanInfiniteLineOrCircle : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ euclideanLine a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def RationalDistanceConcentration : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ euclideanLine a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def QuadraticCountToRationalLocus : Prop := QuadraticPairCountConjecture → FourPointRationalLocus

def QuadraticCountToRealLocus : Prop := QuadraticPairCountConjecture → FourPointRealLocus

def QuadraticCountToUnitSquareLocus : Prop := QuadraticPairCountConjecture → UnitSquareRationalDistanceLocus

def RadicalToLineOutliers : Prop := RadicalHeightBound → EuclideanLineOutlierBound

def RadicalToCircleOutliers : Prop := RadicalHeightBound → EuclideanCircleOutlierBound

def IntersectionRadicalToConcentration : Prop := EuclideanInfiniteLineOrCircle → RadicalHeightBound → RationalDistanceConcentration

end ArithmeticResults.AuxiliaryLemmas
