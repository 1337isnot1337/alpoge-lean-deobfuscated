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
    (hValCast : PowerFreeResidueBoxCount) (hper : PeriodicBoxCountEstimate) (hAux81 : BoxDensitySieveReduction)
    (hSepBezout : SeparableDerivativeBezoutIdentity) (hroots : GoodPrimePowerRootBound) (hmid : MediumPrimeCountOfRootBound)
    (hShifted4 : ShiftedSetCountingInequality) (hShiftedSq : ShiftedSquareBoundOfRadicalBound) (htail : LargePrimeSquareTailReduction)
    (hIff4 : UnivariateBoxDensityTransfer) (htop : ShortIntervalDensityOfBoxDensity) :
    ShortIntervalDensityOfRadicalBound := fun hInput71 =>
  htop (hAux81 hProductSqBound hValCast hper) hIff4 (htail hSepBezout (hmid hroots) hShifted4 (hShiftedSq hInput71))

theorem power_free_density_positive_iff_of_bezout (hSepBezout : SeparableDerivativeBezoutIdentity)
    (hroots : GoodPrimePowerRootBound) (hpos : DensityPositivityOfBezoutAndRoots) :
    PowerFreeDensityPositiveIff :=
  hpos hSepBezout hroots

theorem infinite_power_free_of_radical_bound (hDensity7 : ShortIntervalDensityOfRadicalBound)
    (hpos : PowerFreeDensityPositiveIff) (hinf : InfinitePowerFreeOfPositiveDensity) :
    InfinitePowerFreeOfRadicalBound := fun hInput71 =>
  hinf (hDensity7 hInput71) hpos

theorem short_interval_squarefree_of_radical_bound (hDensity7 : ShortIntervalDensityOfRadicalBound)
    (hAux82 : SquarefreeDensityEqSixDivPiSq) (hsq : SquarefreeIntervalsOfPowerFreeDensity) :
    ShortIntervalSquarefreeOfRadicalBound := fun hInput71 =>
  hsq (hDensity7 hInput71) hAux82

theorem multivariable_density_of_sharp_height (hProductSqBound : LocalDensityProductConvergence)
    (hValCast : PowerFreeResidueBoxCount) (hper : PeriodicBoxCountEstimate) (hAux81 : BoxDensitySieveReduction)
    (hSepBezout : SeparableDerivativeBezoutIdentity) (hroots : GoodPrimePowerRootBound) (hmid : MediumPrimeCountOfRootBound)
    (hShifted4 : ShiftedSetCountingInequality) (hCounts : RootCountBounds) (helim : EliminationExists2)
    (hInit8 : RootCountImpliesTailSieve) (hElimSieve : EliminationImpliesSieveStep)
    (hCompose3 : SieveStepImpliesAllDims) (hValGap3 : SquareDivisorValuationGap)
    (hPrimeRoot2 : PrimeDivisorRootPlace) (hRegular29 : SharpHeightImpliesSquareBound) (hRootHeight2 : RootHeightLogBound)
    (hRootDisc : RootDiscriminantLogBound) (hDensity7 : ArithmeticInputsImplyFewSquares)
    (hDensityChain : ShortIntervalDensityChain) (hConstSplit : SquarefreeConstantSplit)
    (hsep : BezoutImpliesDiscriminantCoprime) (hSqfreeStep : SquarefreeStepInputs)
    (htail : SquarefreeStepImpliesAll) (htop : SquarefreeMainImplication) :
    MultivariableDensityOfSharpHeight := fun hContra =>
  htop (hAux81 hProductSqBound hValCast hper)
    (htail (hSqfreeStep (hCompose3 (hElimSieve helim (hInit8 hCounts)))
      (hDensityChain (hmid hroots) hShifted4
        (hDensity7 hValGap3 hPrimeRoot2 (hRegular29 hContra) hRootHeight2 hRootDisc))
      hConstSplit (hsep hSepBezout)))

end ArithmeticResults
