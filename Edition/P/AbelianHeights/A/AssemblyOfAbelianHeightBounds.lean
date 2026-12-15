/- Reading edition
Combines arithmetic, geometric, torsion, base change and finiteness hypotheses to derive
both the lower and upper abelian height statements.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

theorem height_bounds_of_ingredients (hDualCriterion : DualNumberFieldCriterion) (hFrobPlace : ValuationRingExtension) (inj : InjectiveOfAlgebraicOverRange) (con : GaloisActsTransitivelyOnLifts)
    (loc : ValuationAtMaximalIdeal) (hIntegralConst2 : IntegralAtZeroAndInftyConstant) (hArtinSchreierLift : ArtinSchreierLiftReduction) (hConclusion : ArtinSchreierDifferenceReduction) (hCharacterBound2 : CharacterBoundReduction)
    (hFrobenius8 : FrobeniusPlacesReduction) (tan : Tangent2) (hTripleSupport : FinitePointsOrExceptionalChart) (cur : CurveDichotomyImpliesTorsion) (hCoprimeTorsion : CoprimeTorsionReduction) (hLift68 : Lift)
    (hCoordinates3 : Coordinates2) (gen : GenericFrobeniusReduction) (lan : LangReduction) (red : FrobeniusReductionFromLift) (hCharTorsion : CharTorsionReduction)
    (bas : BaseChangePointsEquiv) (tor : TorusTorsionReduction) (hTorsionArg : TorsionFiniteFromOpenSubgroup) (fib : SemiabelianTorsionReduction) (law : CommutativityReduction)
    (hFinal50 : QuasiFiniteOfFiniteFibers) (top : SemistableBoundReduction) (hConclusionAux4 : UniqueGroupLawReduction) : SemistableModelBound ∧ UniqueCompatibleGroupLaw :=
  have p := hCoprimeTorsion hDualCriterion tan (cur hTripleSupport)
  ⟨top bas p (fib p (hCharTorsion (hCharacterBound2 hIntegralConst2 (hArtinSchreierLift con loc) hConclusion) (hFrobenius8 con loc) (cur hTripleSupport) hCoordinates3 (lan hFrobPlace hLift68 (gen hDualCriterion inj)) (red hLift68))
    (tor bas) hTorsionArg) (law bas) hFinal50, hConclusionAux4 bas⟩

end ArithmeticCore.AbelianHeights2.ArtinSchreier
