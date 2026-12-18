/- Reading edition
Defines, for cone input data, membership in the image of adapted points and the predicate
that prime-indexed projections preserve distances between centered images of adapted
points.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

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
