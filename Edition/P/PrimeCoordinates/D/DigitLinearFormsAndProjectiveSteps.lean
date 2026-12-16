/- Reading edition
Defines family prefix-partition sums, pointwise and digit linear forms, projective
form-companion sums, pairedWindowLift, and fibreInterp supports on digits 0 and j.
-/

module

public import P.PrimeCoordinates.D.DigitFiltrationsAndGrowthFunctions
public import P.PrimeCoordinates.A.AsymptoticFiberInterpolationTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def familyPrefixPartitionSum (W : ResidueClosureModel p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) : W.M.F :=
  coneSum Finset.univ fun α => prefixPartitionSum W n (E α)
def coordLinearCombination {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → SampleDomain → R) : SampleDomain → R := fun ω => ∑ α, a α * E α ω
def digitLinearCombination {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod p :=
  coordLinearCombination (fun α => basePDigit p 0 (a α)) fun α => basePDigit p i ∘ E α
def projectivePairSum {n : ℕ} (q y : LevelFunction W n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (projectiveForm E₁ E₂ s) ⊞₂ y (projectiveCompanion E₁ E₂ s)
def pairedWindowLift (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) : W.M.F :=
  (windowDigitSum D η l j).up (j + 1) E₁ ⊞₂ (windowDigitSum D η l j).up (j + 1) E₂
def projectiveEndpointSupport (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  fibreInterp p C (fun v => D.weightedSupport (γ * (1 - windowIndicator η l)) (projectiveForm (basePDigit p 0 ∘ E₁) (basePDigit p 0 ∘ E₂) v)) s ⊞₂
    fibreInterp p C (fun v => D.weightedSupport (γ * windowIndicator η l) (projectiveForm (basePDigit p j ∘ E₁) (basePDigit p j ∘ E₂) v)) s

end AuxiliaryTheory.PrimeCoordinates
