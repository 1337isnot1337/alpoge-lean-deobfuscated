/- Reading edition
Defines sums of prefix partitions over a family of labelings, linear combinations of
labelings, digit reductions of such combinations, pencil step sums, and sums of
window-supported fibre interpolations along two labelings.
-/

module

public import P.PrimeCoordinates.P.PrefixPartitionGrowthFunctionsPart2

public import P.PrimeCoordinates.A.AsymptoticTransferOfFibreInterpolation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def familyPrefixPartitionSum (W : ResidueClosureModel p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) : W.M.F :=
  coneSum Finset.univ fun α => prefixPartitionSum W n (E α)

def ratio_scalar_descends {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → SampleDomain → R) : SampleDomain → R :=
  fun ω => ∑ α, a α * E α ω

def digitLinearCombination {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod p :=
  ratio_scalar_descends (fun α => slotCompression p 0 (a α)) fun α => slotCompression p i ∘ E α

def component2 {n : ℕ} (q y : LevelFunction W n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (projectiveForm E₁ E₂ s) ⊞₂ y (projectiveCompanion E₁ E₂ s)

def pairedWindowLift (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) : W.M.F :=
  (windowDigitSum D η l j).up (j + 1) E₁ ⊞₂ (windowDigitSum D η l j).up (j + 1) E₂

def projectiveEndpointSupport (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  fibreInterp p C (fun v => D.digitPartition (γ * (1 - windowIndicator η l)) (projectiveForm (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂) v)) s ⊞₂
    fibreInterp p C (fun v => D.digitPartition (γ * windowIndicator η l) (projectiveForm (slotCompression p j ∘ E₁) (slotCompression p j ∘ E₂) v)) s

end AuxiliaryTheory.PrimeCoordinates
