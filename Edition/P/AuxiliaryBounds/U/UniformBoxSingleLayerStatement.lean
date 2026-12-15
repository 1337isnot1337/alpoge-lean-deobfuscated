/- Reading edition
Defines a uniform existence statement for interval profiles at a single layer under
growth, prime weighting, scale separation, and modulus bounds.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def IntervalProfileApproximation : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    GrowthScale ω S G → 100 ≤ T → T ^ c ≤ S → ω.InDyadicRange Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end ZeroEstimates
