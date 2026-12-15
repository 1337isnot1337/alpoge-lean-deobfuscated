/- Reading edition
Defines truncated constant profiles, sums of layered digit contributions, logarithmic
pairings and distances, and a two-profile construction indexed by the projective line.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.P.PencilCombinationSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

def prefixProfile (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W}

def coneSum2 {σ : Type} [Fintype σ] (S : Scheme2 D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : SampleDomain → σ → ZMod (p ^ n)) : W.M.F :=
  coneSum Finset.univ fun α => layeredDigitSum S n (a α) fun ω => E ω α

def blockMinGram (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (b i))

def mass2 (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (a i))

def logDistanceSq2 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, weightDistSq p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (b i))

def pairedCone (S : Scheme2 D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  component2 (layeredDigitSum S n a) (layeredDigitSum S n c) E₁ E₂ v

end ZeroEstimates.Cone
