/- Reading edition
Derives semistability from semiabelian reduction and proves
existence and uniqueness of a compatible group law on a Néron model.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

theorem semistable_model_bound_and_unique_compatible_group_law (hDualCriterion : DualNumberFieldCriterion) (hFrobPlace : ValuationRingExtension) (inj : InjectiveOfAlgebraicOverRange) (con : GaloisActsTransitivelyOnLifts)
    (loc : ValuationAtMaximalIdeal) (hIntegralConst2 : IntegralAtZeroAndInftyConstant) (hArtinSchreierLift : ArtinSchreierLiftReduction) (hConclusion : ArtinSchreierDifferenceReduction) (hCharacterBound2 : CharacterBoundReduction)
    (hFrobenius8 : FrobeniusPlacesReduction) (tan : Tangent2) (hTripleSupport : FinitePointsOrExceptionalChart) (cur : CurveDichotomyImpliesTorsion) (hCoprimeTorsion : CoprimeTorsionReduction) (hLift68 : Lift)
    (hCoordinates3 : Coordinates2) (gen : GenericFrobeniusReduction) (lan : LangReduction) (red : FrobeniusReductionFromLift) (hCharTorsion : CharTorsionReduction)
    (bas : BaseChangePointsEquiv) (tor : TorusTorsionReduction) (hTorsionArg : TorsionFiniteFromOpenSubgroup) (fib : SemiabelianTorsionReduction) (law : CommutativityReduction)
    (hFinal50 : QuasiFiniteOfFiniteFibers) (top : SemistableBoundReduction) (hConclusionAux4 : UniqueGroupLawReduction) : SemistableModelBound ∧ UniqueCompatibleGroupLaw :=
  have p := hCoprimeTorsion hDualCriterion tan (cur hTripleSupport)
  ⟨top bas p (fib p (hCharTorsion (hCharacterBound2 hIntegralConst2 (hArtinSchreierLift con loc) hConclusion) (hFrobenius8 con loc) (cur hTripleSupport) hCoordinates3 (lan hFrobPlace hLift68 (gen hDualCriterion inj)) (red hLift68))
    (tor bas) hTorsionArg) (law bas) hFinal50, hConclusionAux4 bas⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
