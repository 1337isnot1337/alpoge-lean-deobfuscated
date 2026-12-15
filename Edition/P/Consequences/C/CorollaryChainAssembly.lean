/- Reading edition
Combines Bézout, root counting, middle-range, uniformity, and tail estimates into the
parametric bounds. Then derives the separable-polynomial count, the local-condition bound,
the density statement, and the final corollary in sequence.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

theorem assemble_parametric_bounds (hBezout : BoundedDerivativeBezout)
    (hroots : GoodPrimePowerRootCountBound) (hmid : MediumPrimeSquareCountBound) (hShifted5 : ArithmeticProgressionCountingBound)
    (hbounds : ShiftedProductSizeBound) (hsep : ShiftedProductSeparability)
    (hCombine17 : ShiftedSquareBoundFromProductBounds) (hIntermediate11 : EulerTailFromBezoutAndRoots)
    (hSieve5 : FinitePrimeSieveCountBound) (htail : LargeSquareBoundFromShiftEstimates)
    (htop : PowerFreeCountFromSieveEstimates) : PowerFreeCountFromRadical :=
  htop (hIntermediate11 hBezout hroots) hSieve5 (htail hBezout hmid hShifted5 (hCombine17 hbounds hsep))

theorem separable_count_of_bezout (hBezout : BoundedDerivativeBezout)
    (hroots : GoodPrimePowerRootCountBound) (hDensityLower : DensityLowerBoundFromBezoutAndRoots) :
    PowerFreeDensityLowerBound :=
  hDensityLower hBezout hroots

theorem local_bound_of_parametric (hPowerFree : PowerFreeCountFromRadical)
    (hDensityLower : PowerFreeDensityLowerBound) (hDyadic5 : DyadicExistenceFromCountAndDensity) :
    DyadicExistenceFromRadical :=
  hDyadic5 hPowerFree hDensityLower

theorem squarefree_density_of_parametric (hPowerFree : PowerFreeCountFromRadical)
    (hDensity8 : SquarefreeDensityOfX2) (hsq : SquarefreeCountFromPowerFreeCount) :
    SquarefreeCountFromRadical :=
  hsq hPowerFree hDensity8

theorem final_corollary_of_density (hsq : SquarefreeCountFromRadical)
    (hImplies2 : SquarefreeExistenceFromCount) : SquarefreeExistenceFromRadical :=
  hImplies2 hsq

end ArithmeticResults.PolynomialSieveBounds
