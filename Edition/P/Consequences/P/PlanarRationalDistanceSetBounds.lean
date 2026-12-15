/- Reading edition
Defines distance bounds relative to marked points, line and circle exceptions, cardinality
and porosity conclusions, and exceptional point conditions for four prescribed rational
distances.
-/

module
public import P.Consequences.A.ArithmeticSizeBoundsAndGrowthEnvelopes
public import P.Consequences.R.RationalDistanceConjecturesAndCounting

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

section Metric

variable {α : Type} [PseudoMetricSpace α]

def BoundedPointConfiguration {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, BoundedRationalDistance g (p i) (p j)

def BoundedDistancesTo {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, BoundedRationalDistance b z (p i)

def FivePointDistancePropagation (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), BoundedPointConfiguration g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → BoundedDistancesTo g (Set.range w) u → BoundedDistancesTo b (S ∩ Γ) u

end Metric

def IsLineOrCircle (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = euclideanLine a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def TwentyPointConfiguration (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsRationalDistanceSet S ∧ BoundedPointConfiguration g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def LineDistancePropagation (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsRationalDistanceSet S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → FivePointDistancePropagation 2 g (B g) S (euclideanLine a b c)

def CircleDistancePropagation (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsRationalDistanceSet S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      FivePointDistancePropagation 3 g (B g) S (Metric.sphere c r)

def DistancesBoundedOffLineOrCircle (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p → BoundedDistancesTo (B g) S p ∨ ∃ Γ, IsLineOrCircle Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ BoundedDistancesTo (B g) (S \ Γ) p

def FewOutliersOrBoundedDistances (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p → (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ BoundedDistancesTo (B g) S p

def BoundedOutliersOrBoundedDistances (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p →
      (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4 ∧ BoundedDistancesTo (B g) (S \ Γ) p) ∨
        BoundedDistancesTo (B g) S p

def FewOutliersOrBoundedCardinality (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p → (∃ Γ, IsLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def BoundedDegreeVanishingPolynomial (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def UniformPorosityBound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    TwentyPointConfiguration g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def RationalFourPointExceptionalBound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, RatHeightBound g (P i).1 ∧ RatHeightBound g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → Exceptional2 (B g) ![x, y]

def RealFourPointExceptionalBound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → HasNoncollinearTriple P →
    (∀ i, RatHeightBound g (P i).1 ∧ RatHeightBound g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        Exceptional2 (B g) ![x, y]

def UnitSquareExceptionalBound (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → Exceptional2 b ![x, y]

def twelveTermAbsSum (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := growthIterate (uniformParameterBound A) 12

end ArithmeticResults.HomogeneousMap
