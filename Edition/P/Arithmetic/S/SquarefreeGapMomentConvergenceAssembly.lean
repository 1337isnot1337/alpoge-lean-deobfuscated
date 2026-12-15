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
    (hConjEq : RunStructureFromHyps) (hCongr6 : LargePrimeSquareCoverage) (hSBound2 : SquarefreeDivisorRadicalBound)
    (hSpec31 : DenseSubintervalSelection) (hInvariant : SmallProductSubsetSelection) (hTailContraction : DyadicRunCountFromHyps)
    (hMinimal : SquarefreeGapLengthBound) (hInvar : PrimeSquareCongruenceCount) (hInv : ReciprocalSquareTailBound)
    (reduce_step : RunCountFromDyadic) (hFixedPt : PeriodicCountingEstimate)
    (hBase39 : SieveGapPredicatePeriodic) (hDiffAux3 : SieveApproxFromHyps) (hLAux3 : NextSquarefreeGapCharacterization)
    (hPrimeBound8 : LargePrimeSquareShiftCount) (hChain11 : GapDensityCauchyFromHyps) (hMinimalInput : GapBoundsFromShortRuns)
    (hExpandEq : SquarefreeGapMomentReindexing) (hSplit4 : GapMomentSplitFromHyps) (transfer_step : LargeGapTailFromHyps)
    (finish_step : GapMomentCauchyFromHyps) (hColumns : CauchyModulusLimit) :
    GapMomentLimitExists c := by
  have hMinimalData := hMinimalInput hMinimal
  have hReduced12 := reduce_step c (hTailContraction c (hConjEq c hc hCongr6 hSBound2 hSpec31 hInvariant) hMinimal hInvar hInv)
  have hFinal21 := finish_step c (hSplit4 hExpandEq hMinimalData) (transfer_step c hReduced12 hLAux3 hMinimalData hInv)
    (hChain11 hFixedPt hBase39 (hDiffAux3 hLAux3 hPrimeBound8))
  intro a A hA hAa
  exact hColumns (squarefreeGapMoment A) (gapMomentConstant c a) fun j N N' h₁ h₂ => hFinal21 a A hA hAa j N N' h₁ h₂

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
