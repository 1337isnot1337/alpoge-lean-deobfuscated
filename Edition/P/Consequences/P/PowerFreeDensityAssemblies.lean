/- Reading edition
Combines sieve, root counting, Bezout and height inputs to derive short interval density,
positivity criteria, infinitude of power-free values and squarefree results from radical
bounds.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

namespace ArithmeticResults

theorem short_interval_density_of_radical_bound (hProductSqBound : LocalDensityProductConvergence)
    (hValCast : PowerFreeResidueBoxCount) (hper : PeriodicBoxCountEstimate) (hErrorBound19 : BoxDensitySieveReduction)
    (hBezout : SeparableDerivativeBezoutIdentity) (hroots : GoodPrimePowerRootBound) (hmid : MediumPrimeCountOfRootBound)
    (hUniform2 : ShiftedSetCountingInequality) (hEstimate4 : ShiftedSquareBoundOfRadicalBound) (htail : LargePrimeSquareTailReduction)
    (hIff4 : UnivariateBoxDensityTransfer) (htop : ShortIntervalDensityOfBoxDensity) :
    ShortIntervalDensityOfRadicalBound := fun hMemRadical =>
  htop (hErrorBound19 hProductSqBound hValCast hper) hIff4 (htail hBezout (hmid hroots) hUniform2 (hEstimate4 hMemRadical))

theorem power_free_density_positive_iff_of_bezout (hBezout : SeparableDerivativeBezoutIdentity)
    (hroots : GoodPrimePowerRootBound) (hpos : DensityPositivityOfBezoutAndRoots) :
    PowerFreeDensityPositiveIff :=
  hpos hBezout hroots

theorem infinite_power_free_of_radical_bound (hLatticeNorm : ShortIntervalDensityOfRadicalBound)
    (hpos : PowerFreeDensityPositiveIff) (hinf : InfinitePowerFreeOfPositiveDensity) :
    InfinitePowerFreeOfRadicalBound := fun hMemRadical =>
  hinf (hLatticeNorm hMemRadical) hpos

theorem short_interval_squarefree_of_radical_bound (hLatticeNorm : ShortIntervalDensityOfRadicalBound)
    (hVal2 : SquarefreeDensityEqSixDivPiSq) (hsq : SquarefreeIntervalsOfPowerFreeDensity) :
    ShortIntervalSquarefreeOfRadicalBound := fun hMemRadical =>
  hsq (hLatticeNorm hMemRadical) hVal2

theorem multivariable_density_of_sharp_height (hProductSqBound : LocalDensityProductConvergence)
    (hValCast : PowerFreeResidueBoxCount) (hper : PeriodicBoxCountEstimate) (hErrorBound19 : BoxDensitySieveReduction)
    (hBezout : SeparableDerivativeBezoutIdentity) (hroots : GoodPrimePowerRootBound) (hmid : MediumPrimeCountOfRootBound)
    (hUniform2 : ShiftedSetCountingInequality) (hPointSet : RootCountBounds) (helim : EliminationExists2)
    (hInit8 : RootCountImpliesTailSieve) (hStep17 : EliminationImpliesSieveStep)
    (hCompose3 : SieveStepImpliesAllDims) (hGrowthLin : SquareDivisorValuationGap)
    (hLiesOver : PrimeDivisorRootPlace) (hRegular29 : SharpHeightImpliesSquareBound) (hHeightBound4 : RootHeightLogBound)
    (hDiscr : RootDiscriminantLogBound) (hLatticeNorm : ArithmeticInputsImplyFewSquares)
    (hCombine7 : ShortIntervalDensityChain) (hSeparable7 : SquarefreeConstantSplit)
    (hsep : BezoutImpliesDiscriminantCoprime) (hAux34 : SquarefreeStepInputs)
    (htail : SquarefreeStepImpliesAll) (htop : SquarefreeMainImplication) :
    MultivariableDensityOfSharpHeight := fun hSAux =>
  htop (hErrorBound19 hProductSqBound hValCast hper)
    (htail (hAux34 (hCompose3 (hStep17 helim (hInit8 hPointSet)))
      (hCombine7 (hmid hroots) hUniform2
        (hLatticeNorm hGrowthLin hLiesOver (hRegular29 hSAux) hHeightBound4 hDiscr))
      hSeparable7 (hsep hBezout)))

end ArithmeticResults
