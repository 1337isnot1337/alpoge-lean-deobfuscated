/- Reading edition
Defines admissibility of a prime-indexed family of decreasing weight profiles by requiring
uniform bounds by the scale, a bounded index type, and logarithmic prime budgets.
-/

module
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def HasUniformProfileBounds {σ : Type} [Fintype σ] (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ P ∈ ω.S, (∀ α, IsDecreasingProfile n (a P α)) ∧ ∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S

end ZeroEstimates
