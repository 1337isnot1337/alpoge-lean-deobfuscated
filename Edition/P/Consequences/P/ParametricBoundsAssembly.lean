/- Reading edition
Combines product, factor, elimination, prime counting, and base-case hypotheses to obtain
bounds in every dimension. It then chains these with discriminant, height, and separation
estimates into the main parametric statements.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

theorem reduction_holds_all_dimensions (hProductSqBound : PolynomialProductSizeBound) (hFactorSize : PolynomialFactorSizeBound)
    (hPairElim : PairEliminationFromProductBound) (helim : FamilyEliminationFromPairBounds)
    (hZeroCounts : EffectivePolynomialZeroCounts) (hprimes : FiberSieveFromZeroCounts)
    (hbase : CommonPrimeSieveBase) (hStep17 : CommonPrimeStepFromElimination) :
    EffectiveCommonPrimeSieve := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact hStep17 (helim hProductSqBound hFactorSize (hPairElim hProductSqBound)) (hprimes hZeroCounts) n ih

theorem combine_reductions_to_main (hCommon5 : EffectiveCommonPrimeSieve) (hProductSqBound : PolynomialProductSizeBound)
    (hFactorSize : PolynomialFactorSizeBound) (hUniformBound16 : ShiftValuationBoundFromIndex) (hRootHeight : EffectiveRootHeightBound2)
    (hdisc : EffectiveFieldDiscriminantBound) (hShiftBound7 : ShiftBoundFromValuationsAndHeights)
    (hGoodTail : GoodPrimeTailFromShiftBound) (hmid : MediumPrimeSquareCountBound) (hShifted3 : ArithmeticProgressionCountingBound)
    (hValGap2 : RootValuationBoundOfPrimeSquareDvd) (hPrimeRoot : IrreducibleFactorWithRootAbovePrime) (hContentSplit : ContentSplitFromFactorBound)
    (hsep : DerivativeBezoutFromProductBound) (hbase : LargeSquareTailBase) (hStep17 : SquareTailStepFromSieveBounds) :
    EffectiveSquareTailFromIndex := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact hStep17 C hCommon5
      (hGoodTail C hmid hShifted3 (hShiftBound7 C hValGap2 hPrimeRoot (hUniformBound16 C hC) hRootHeight hdisc))
      (hContentSplit hFactorSize) (hsep hProductSqBound) n ih

theorem main_theorem_of_components2 (hProductSqBound : PolynomialProductSizeBound) (hFactorSize : PolynomialFactorSizeBound)
    (hPairElim : PairEliminationFromProductBound) (helim : FamilyEliminationFromPairBounds)
    (hZeroCounts : EffectivePolynomialZeroCounts) (hprimes : FiberSieveFromZeroCounts)
    (hbase : CommonPrimeSieveBase) (hStep17 : CommonPrimeStepFromElimination)
    (hUniformBound16 : ShiftValuationBoundFromIndex) (hRootHeight : EffectiveRootHeightBound2)
    (hdisc : EffectiveFieldDiscriminantBound) (hShiftBound7 : ShiftBoundFromValuationsAndHeights)
    (hGoodTail : GoodPrimeTailFromShiftBound) (hmid : MediumPrimeSquareCountBound) (hShifted3 : ArithmeticProgressionCountingBound)
    (hValGap2 : RootValuationBoundOfPrimeSquareDvd) (hPrimeRoot : IrreducibleFactorWithRootAbovePrime) (hContentSplit : ContentSplitFromFactorBound)
    (hsep : DerivativeBezoutFromProductBound) (hSepAux4 : LargeSquareTailBase)
    (hSquareTail : SquareTailStepFromSieveBounds) (hTail36 : EulerProductErrorFromSquareTail)
    (hres : SiftedResidueBoxCardinality) (hper : PeriodicBoxCountingBound) (htop : EffectiveDensityFromSieveBounds) :
    BoxDensityFromEffectiveIndex :=
  htop hres hper hTail36
    (combine_reductions_to_main
      (reduction_holds_all_dimensions hProductSqBound hFactorSize hPairElim helim hZeroCounts hprimes hbase hStep17)
      hProductSqBound hFactorSize hUniformBound16 hRootHeight hdisc hShiftBound7 hGoodTail hmid hShifted3 hValGap2 hPrimeRoot hContentSplit hsep
      hSepAux4 hSquareTail)

end ArithmeticResults.PolynomialSieveBounds
