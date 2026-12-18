/- Reading edition
Defines two LevelFunction constructions, weightedGeneratorSum as the coneSum of
a (l, k) • (T l).G (k + 1) over Λ × Fin n and complementWindowLevel as
weightedDigitConeSum with weight 1 - ∑ l ∈ Λ, windowIndicator η l.
-/

module

public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def weightedGeneratorSum (T : ∀ l : Λ, IntervalDimensionModel D n η l) (a : Λ × Fin n → ℝ≥0) : LevelFunction W n := fun E =>
  coneSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def complementWindowLevel (D : WeightedSupportSystem W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : LevelFunction W n := weightedDigitConeSum D n fun _ => 1 - ∑ l ∈ Λ, windowIndicator η l

end AuxiliaryTheory.PrimeCoordinates
