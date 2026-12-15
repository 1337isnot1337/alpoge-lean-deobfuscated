/- Reading edition
Combines sixteen component facts on extensions, sums, heights, uniformizers, small bases
and flatness to establish the bundled rational place facts.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem rational_places_facts_of_components (h1 : ExtensionFact) (h2 : FinitePlaceRestriction) (h3 : FinitePlaceNormalization2) (h4 : PlainFactsStatement) (h5 : InfiniteSumFact) (baseFact : FiniteFibreFact)
    (h7 : BelowFromSumFormulas) (heightFromSum : HeightMatchFromSumFormulas) (sumFromHeight : SumFormulaFromHeightMatch) (monotonicityFact : MonotonicityFromPlainFacts) (uniformizerFact : UniformizerFact)
    (h12 : CorrectionSumFact) (h13 : SmallBasisFact) (approxFromBasis : ApproximationFromSmallBasis) (logChartReduction : HeightApproximationReduction) (flatFact : FlatFact) : PlaceProperties :=
  ⟨h1, h2, h3, h4, h7 h5 baseFact, heightFromSum h5 baseFact, sumFromHeight (heightFromSum h5 baseFact), monotonicityFact h4 (heightFromSum h5 baseFact), uniformizerFact, h12,
    logChartReduction h4 (heightFromSum h5 baseFact) uniformizerFact (approxFromBasis h13), flatFact⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
