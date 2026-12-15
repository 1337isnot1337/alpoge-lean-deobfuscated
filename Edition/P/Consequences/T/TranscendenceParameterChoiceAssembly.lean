/- Reading edition
Combines the full list of analytic, interpolation, factorization and parameter lemmas to
establish the transcendence parameter choice statement for the auxiliary Weierstrass
construction.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

theorem transcendence_parameter_choice_holds (hFrameCoords2 : PolarizationDirectionalVanish) (hHeightAux23 : AuxFunctionAnalyticAt)
    (hShiftedHalfPeriod : ShiftedHalfPeriodNotInLattice) (hSumAux20 : CauchyDerivativeEstimate) (hFinalEstimate6 : StripInterpolationAssembly)
    (hTorsionIndex : TranslateShiftsTorsionIndex) (hBilinearBounds : BilinearBoundsFromShift) (hFactorization12 : FactorizationFromLatticeAvoidance)
    (hGroupEstimate2 : TaylorCoefficientBoundAssembly) (hReduction34 : PigeonholeParameterInequality) (hConclusion9 : ParameterChoiceInequalities)
    (hTaylorSmallness : TaylorSmallnessAssembly) (hVanishingCombination : VanishingCombinationAssembly) : TranscendenceParameterChoice :=
  fun hRelation hDiscr hConstruct hInput24 =>
    hVanishingCombination hFrameCoords2 hHeightAux23 hShiftedHalfPeriod hInput24 (hBilinearBounds hTorsionIndex) hReduction34
      (hTaylorSmallness (hFinalEstimate6 hRelation hDiscr) (hBilinearBounds hTorsionIndex) (hFactorization12 hShiftedHalfPeriod) (hGroupEstimate2 hHeightAux23 hShiftedHalfPeriod hSumAux20)
        hConclusion9) hConstruct

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
