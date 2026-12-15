/- Reading edition
Combines auxiliary data and truncated prime sum estimates for a single j-height and
defines a further implication incorporating paired j-height bounds.
-/

module
public import P.Consequences.T.TruncatedJPrimeBoundsFromThousand
public import P.Consequences.P.PeriodCopyFourierApproximationConditions
public import P.Consequences.P.PeriodMultipliersAndScalarGaloisActionPart3

@[expose] public section

namespace ArithmeticResults

theorem single_j_height_of_auxiliary_data (auxDataExists : AuxiliaryFunctionExists) (auxDataStep : PeriodCopiesToGoodApprox)
    (hPowEq2 : AuxiliaryDataImpliesJointConclusions) (auxJPrimeSum : AuxiliaryDataImpliesJPrimeSumBound) (jHeightFromSum : JHeightFromTruncatedPrimeSum)
    (hTop : CombineSingleJHeightEstimates) : LargeGaloisImageOfHeightRadicalBound :=
  have hL : LiftStatement := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := auxDataExists p t hp ht
    exact auxDataStep p t N₀ m₀ c F hp ht h
  hTop jHeightFromSum (auxJPrimeSum hL) (hPowEq2 hL).1

def CombineSingleAndPairedJHeightBounds : Prop :=
  LargeGaloisImageOfHeightRadicalBound → TorsionPrimeFourthRootBound → PairedJPrimeSumBound → PairJHeightFromTruncatedPrimeSum →
    LargePrimeGaloisImageReduction → IsogenyOfBaseFieldLatticeMap → IsogenyOfHeightRadicalAndTorsion

end ArithmeticResults
