/- Reading edition
Defines the property that, at every prime, the growth rate of the intersection of
Frobenius lifts of two subobjects equals the dimension of the intersection of their
reductions.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

def LiftIntersectionMatchesReductionDim (A : ArithmeticModel) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.growthRate ((A.pl P).T.joinShiftedUnit 1 (A.placeImage P S) ⊓ (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S')) =
      FiniteRankModel.size2 (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end ZeroEstimates
