/- Reading edition
Combines analytic, periodicity, independence, dimension and primality inputs on theta
functions to derive the level property, the main theorem, and rationality of constant
functions.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem level_property_of_inputs (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    (hPrimeOfCard : ThetaIdealPrimeReduction) (hQInput2 : TranscendenceDegreeReduction)
    (hQP : ThetaTranslationFormula) (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (hInput40 : PrimalityIndependentOfEmbedding) (hTheta27 : PrimeEqualityByDimension) (hExpansionAux2 : AnalyticDescentReduction)
    (hAux55 : AnalyticDescentGenusZero) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    AnalyticRelationsDescend g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact hAux55 M hM
  · exact hExpansionAux2 hAn hNull (hPrimeOfCard hAn) (hQInput2 hAn hQP baseInput10 hInd5) hInput40 hTheta27 g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem theta_main_of_inputs (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    (hPrimeOfCard : ThetaIdealPrimeReduction) (hQInput2 : TranscendenceDegreeReduction)
    (hQP : ThetaTranslationFormula) (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (hInput40 : PrimalityIndependentOfEmbedding) (hTheta27 : PrimeEqualityByDimension) (hExpansionAux2 : AnalyticDescentReduction)
    (hAux55 : AnalyticDescentGenusZero) (hRI : ThetaConclusionAssembly)
    (hMain31 : ThetaIdealBaseChangeEventually) : aeRelationsAlgebraic :=
  hRI (fun _ => ⟨2, two_pos, fun M hM hModulus =>
    level_property_of_inputs hAn hNull hPrimeOfCard hQInput2 hQP baseInput10 hInd5 hInput40 hTheta27 hExpansionAux2 hAux55
      _ M hM hModulus⟩) hMain31

theorem constant_functions_rational_of_inputs (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    (hPrimeOfCard : ThetaIdealPrimeReduction) (hQInput2 : TranscendenceDegreeReduction)
    (hQP : ThetaTranslationFormula) (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (hInput40 : PrimalityIndependentOfEmbedding) (hTheta27 : PrimeEqualityByDimension) (hExpansionAux2 : AnalyticDescentReduction)
    (hAux55 : AnalyticDescentGenusZero) (hEvenInput : FunctionFieldDescentReduction)
    (hAnalyticStep2 : RationalityFromPrimality) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    constantFunctionsRational g M hM :=
  hEvenInput hAn hNull g M hM
    (level_property_of_inputs hAn hNull hPrimeOfCard hQInput2 hQP baseInput10 hInd5 hInput40 hTheta27 hExpansionAux2 hAux55
      g M hM h2)
    (hAnalyticStep2 (hPrimeOfCard hAn) g M hM)

end ArithmeticCore.AbelianHeights2
