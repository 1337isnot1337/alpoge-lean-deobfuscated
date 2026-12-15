/- Reading edition
Combines radical bounds, squarefree gap estimates, periodic approximations and a Cauchy
criterion to obtain an explicit convergence rate for positive moments of squarefree gaps.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements
public import P.Arithmetic.G.GapMomentLimitExists

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem gap_moment_limit_of_aux_bounds {c : ℕ → ℕ → ℕ} (hc : ConsecutiveProductRadicalBound2 c)
    (hConjEq : RunStructureFromHyps) (hCongr6 : LargePrimeSquareCoverage) (hDecomp59 : SquarefreeDivisorRadicalBound)
    (hSpec31 : DenseSubintervalSelection) (hSubset74 : SmallProductSubsetSelection) (hDyadic4 : DyadicRunCountFromHyps)
    (hGapLen : SquarefreeGapLengthBound) (hInvar : PrimeSquareCongruenceCount) (hInv : ReciprocalSquareTailBound)
    (reduce_step : RunCountFromDyadic) (hPeriodic20 : PeriodicCountingEstimate)
    (hBase39 : SieveGapPredicatePeriodic) (hSieve4 : SieveApproxFromHyps) (hGapChar2 : NextSquarefreeGapCharacterization)
    (hShiftCount2 : LargePrimeSquareShiftCount) (hChain11 : GapDensityCauchyFromHyps) (hShortRuns : GapBoundsFromShortRuns)
    (hReindex11 : SquarefreeGapMomentReindexing) (hSplit4 : GapMomentSplitFromHyps) (transfer_step : LargeGapTailFromHyps)
    (finish_step : GapMomentCauchyFromHyps) (hCauchy4 : CauchyModulusLimit) :
    GapMomentLimitExists c := by
  have hMinimalData := hShortRuns hGapLen
  have hReduced12 := reduce_step c (hDyadic4 c (hConjEq c hc hCongr6 hDecomp59 hSpec31 hSubset74) hGapLen hInvar hInv)
  have hFinal21 := finish_step c (hSplit4 hReindex11 hMinimalData) (transfer_step c hReduced12 hGapChar2 hMinimalData hInv)
    (hChain11 hPeriodic20 hBase39 (hSieve4 hGapChar2 hShiftCount2))
  intro a A hA hAa
  exact hCauchy4 (squarefreeGapMoment A) (gapMomentConstant c a) fun j N N' h₁ h₂ => hFinal21 a A hA hAa j N N' h₁ h₂

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
