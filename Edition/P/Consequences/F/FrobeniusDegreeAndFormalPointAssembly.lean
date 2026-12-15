/- Reading edition
Combines rational function degree identities, Frobenius kernel counts, bad reduction
formulas and formal point comparisons to derive a sequence of conditional results for
Weierstrass curves.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem frobenius_growth_of_degree_identities (hParallelogram2 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hFrobAction : FrobeniusActionRationalXRep) (hKernelCard : SignedFrobeniusKernelCard) (hGoodReduction8 : DegreeCriteriaImplyGoodReduction) : GoodReductionTraceAndFrobenius :=
  hGoodReduction8 hParallelogram2 hSub hFrobAction hKernelCard

theorem frobenius_result_of_both_reductions (hParallelogram2 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hFrobAction : FrobeniusActionRationalXRep) (hKernelCard : SignedFrobeniusKernelCard) (hGoodReduction8 : DegreeCriteriaImplyGoodReduction) (hBadReduction : BadReductionTraceAndFrobenius)
    (hTraceBounds3 : ReductionCasesImplyTraceBounds) : primeTraceReductionBounds :=
  hTraceBounds3 (frobenius_growth_of_degree_identities hParallelogram2 hSub hFrobAction hKernelCard hGoodReduction8) hBadReduction

theorem consequence_of_frobenius_result (hTraceBounds3 : primeTraceReductionBounds) (hCoeffBound63 : coefficientBoundOfPrimeTraceBounds) :
    WeierstrassCoefficientBound :=
  hCoeffBound63 hTraceBounds3

theorem formal_point_result_of_uniqueness (hUniqueness : FormalSecondCoordinateUnique) (hLogDiv : CoordinateUniquenessImpliesLogDiv) : FormalLogPrimeDivisibility :=
  hLogDiv hUniqueness

theorem formal_comparison_of_frobenius_data (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hEvalTrans : FormalPointEvaluationAndTranscendence) (hChordSum : EvaluatedChordTripleSumZero)
    (hParallelogram2 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition) (hFrobAction : FrobeniusActionRationalXRep)
    (hKernelCard : SignedFrobeniusKernelCard) (hGoodReduction8 : DegreeCriteriaImplyGoodReduction) (hBadReduction : BadReductionTraceAndFrobenius) (hLogDiv : CoordinateUniquenessImpliesLogDiv)
    (hType : FrobeniusImpliesLogCongruences) : IntegralPointLogCongruences :=
  hType hFrobenius hAdd hEvalTrans hChordSum (frobenius_growth_of_degree_identities hParallelogram2 hSub hFrobAction hKernelCard hGoodReduction8) hBadReduction
    (formal_point_result_of_uniqueness hUniqueness hLogDiv)

theorem formal_sum_result_of_comparison (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hSpec9 : FormalLogUniquenessAndCoefficients) (hEvalTrans : FormalPointEvaluationAndTranscendence)
    (hChordSum : EvaluatedChordTripleSumZero) (hParallelogram2 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hFrobAction : FrobeniusActionRationalXRep) (hKernelCard : SignedFrobeniusKernelCard) (hGoodReduction8 : DegreeCriteriaImplyGoodReduction) (hBadReduction : BadReductionTraceAndFrobenius)
    (hLogDiv : CoordinateUniquenessImpliesLogDiv) (hType : FrobeniusImpliesLogCongruences) (hReconstruct2 : FormalLogReconstructionCriterion) : LogCongruencesGiveIntegralPoint :=
  hReconstruct2 hUniqueness hSpec9
    (formal_comparison_of_frobenius_data hUniqueness hFrobenius hAdd hEvalTrans hChordSum hParallelogram2 hSub hFrobAction hKernelCard hGoodReduction8 hBadReduction hLogDiv
      hType)

theorem combine_formal_and_frobenius_results (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hSpec9 : FormalLogUniquenessAndCoefficients) (hEvalTrans : FormalPointEvaluationAndTranscendence)
    (hChordSum : EvaluatedChordTripleSumZero) (hParallelogram2 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hFrobAction : FrobeniusActionRationalXRep) (hKernelCard : SignedFrobeniusKernelCard) (hGoodReduction8 : DegreeCriteriaImplyGoodReduction) (hBadReduction : BadReductionTraceAndFrobenius)
    (hTraceBounds3 : ReductionCasesImplyTraceBounds) (hLogDiv : CoordinateUniquenessImpliesLogDiv) (hType : FrobeniusImpliesLogCongruences) (hReconstruct2 : FormalLogReconstructionCriterion)
    (hRecurrence7 : RecurrenceImpliesLogCongruences) (hAnalyticReal : AnalyticFormalPointRealization) (hCoeffBound63 : coefficientBoundOfPrimeTraceBounds)
    (hIntegral49 : FormalLogAndAnalyticAssembly) : eichlerNegInverseYIntegralExpansion :=
  hIntegral49
    (formal_sum_result_of_comparison hUniqueness hFrobenius hAdd hSpec9 hEvalTrans hChordSum hParallelogram2 hSub hFrobAction hKernelCard hGoodReduction8 hBadReduction hLogDiv
      hType hReconstruct2)
    hRecurrence7 hAnalyticReal hSpec9 hUniqueness
    (consequence_of_frobenius_result (frobenius_result_of_both_reductions hParallelogram2 hSub hFrobAction hKernelCard hGoodReduction8 hBadReduction hTraceBounds3) hCoeffBound63)

end ArithmeticResults
