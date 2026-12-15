/- Reading edition
Defines the condition that the growth rate of intersecting two shifted Frobenius lifts
equals the dimension of the intersection of their reductions.
-/

module

public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

def LiftIntersectionMatchesReductionDim (A : ArithmeticModel) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.growthRate ((A.pl P).T.joinShiftedUnit 1 (A.placeImage P S) ⊓ (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S')) =
      FiniteRankModel.size2 (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end ZeroEstimates
