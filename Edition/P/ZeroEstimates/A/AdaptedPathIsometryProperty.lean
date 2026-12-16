/- Reading edition
Defines when a vector comes from an adapted partition path and states that reduction at
every prime preserves distances between centered parts of such assembled vectors.
-/

module

public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

def InAdaptedPathRange (A : ArithmeticModel) (u : A.M.F) : Prop := ∃ x : PartitionPath CoordSlot, x.IsFinitelyAdapted ∧ A.F x = u

def AdaptedPathDistanceIdentity (A : ArithmeticModel) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : PartitionPath CoordSlot), x.IsFinitelyAdapted → x'.IsFinitelyAdapted →
    dist ((A.pl ℓ).nu2 (A.F x)) ((A.pl ℓ).nu2 (A.F x')) = dist (A.F x).center2 (A.F x').center2

end ZeroEstimates
