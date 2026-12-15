/- Reading edition
Combines all step propositions of the pair argument with curve, degree and positivity
hypotheses to derive the core statement.
-/

import P.Arithmetic.P.PairArgumentStepStatements

namespace ArithmeticCore.ValuedFunctionFields.Pair

theorem core_of_inputs2 (h1 : RatiosGenerateFieldOfCurveFacts) (h2 : GermUniquenessOfRatioGeneration) (h3 : DegreeReductionOfGermUniqueness) (h4 : DivisorFromSubspaceReduction) (h5 : RelativeHeightBoundsOfCurveFacts) (hAux71 : VanishingSubspaceReduction)
    (h7 : PencilPowerRankBoundOfCurveFacts) (hCubeTwist : MixedPowerRankBoundOfPencilBound) (hPowerGrowth3 : PowerGrowthReduction) (hTwistMono2 : LocalPointDataOfCurveFacts) (g : AsymptoticRestrictionStatement) (h12 : MovingMomentBoundOfFieldFacts) (h13 : SubspaceDegreeEstimatesOfValuationFacts)
    (hConjugacy : GradedTranslationSpaceOfValuationFacts) (hPairNorm : PairNormReduction) (hCovolume2 : PairCovolumeReduction) (hSignedSum : SignedSumReduction) (hDualStep2 : DualOfPairing) (hConjTransport : ConjugateTransportReduction)
    (hCore19 : CoreOfAuxiliaryResults) (c : FunctionFieldInputs) (a : NormMeanDegreeAxioms) (b : MainResults) (p : DerivationLiftProperty) (s : HeightGrowthBounds) (n : Count2) : Core :=
  have pl := hPairNorm a g (hConjugacy a)
  have hCombined := hCovolume2 a (h12 c a) (h13 a) (hConjugacy a) pl
  hCore19 c a b s n (hPowerGrowth3 c (h3 c (h2 c (h1 c))) (h4 c) (hCubeTwist c (h5 c) (hAux71 c) (h7 c))) (hTwistMono2 c) (h12 c a) (h13 a) (hConjugacy a) hCombined
    (hSignedSum a g (h12 c a) (h13 a) (hConjugacy a) pl hCombined) (hDualStep2 c p) (hConjTransport c a b g (h13 a) (hConjugacy a) pl hCombined)

end ArithmeticCore.ValuedFunctionFields.Pair
