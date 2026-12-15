/- Reading edition
Defines a level function as a weighted box sum of tower generators and a complementary
level function built from one minus the sum of window indicators over a finite scale set.
-/

module

public import P.AuxiliaryBounds.R.RowInterpolationOfLevelFunctions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def weightedGeneratorSum (T : ∀ l : Λ, WindowTower D n η l) (a : Λ × Fin n → ℝ≥0) : DigitFamily W n := fun E =>
  coneSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def remainingDigitSum (D : WeightedSupportData W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : DigitFamily W n :=
  digitWeightedSum D n fun _ => 1 - ∑ l ∈ Λ, windowWeight η l

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
