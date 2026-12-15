/- Reading edition
Organizes the algebraic and analytic hypotheses and combines atlas existence, height
bounds, projection changes, canonical weights, and positivity to obtain the logarithmic
forms statement.
-/

import P.GeometricBounds.A.AlgebraicAtlasAnalyticModels

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2

def IntegralModelReduction : Prop := Log2.ExistsModelForHomogeneousFamily → LocalChartsAtMaximalIdeals
def LocalizationTransferReduction : Prop := PrincipalLocalizationFacts → MonomialChartLocalization
def MonomialChartModelReduction : Prop := ExistsDominatingTranscendenceBasisRatios → DerivationBasisFacts → LocalChartsAtMaximalIdeals → PrincipalLocalizationFacts → MonomialChartLocalization → FiniteLocalizationCover → MonomialChartModelExistence
def CompatibleSectionReduction : Prop := DerivationBasisFacts → PrincipalLocalizationFacts → JacobianRatioIntegrality → CompatibleSectionExistence
def SmoothPresentationOfDerivationBasisFacts : Prop := DerivationBasisFacts → SmoothJacobianPresentation
def PolynomialCoverReduction : Prop := RootMonodromy → PeriodEmbeddingFacts → PrimitiveCoverFinite
def DerivationCompatibilityReduction : Prop := PeriodEmbeddingFacts → PrimitiveCoverFinite → PrimitiveDerivationsCompatible
def AffinePointBoundsReduction : Prop := EvaluationBoundOfDomination → PeriodEmbeddingFacts → PrimitiveAdmissibleBounds
def AffineCoverConditionReduction : Prop := polynomialGrowthRepresentation → DominationOfLinearCombinationBound → PeriodEmbeddingFacts → ClopenEvalHeightRestriction
def AdaptedChartExistenceReduction : Prop := BoxEstimates → ExistsPeriodRepresentationWithDenominator → PeriodEmbeddingFacts → PrimitiveCoverFinite → PrimitiveDerivationsCompatible → PrimitiveAdmissibleBounds → ClopenEvalHeightRestriction →
  GoodModelExistence
def CoordinateLocalHomeomorphReduction : Prop := SmoothJacobianPresentation → CharacterSpaceClosedEmbedding → ChartLocalHomeomorph
def JacobianChartChangeReduction : Prop := BoxEstimates → CommonChartDomainFacts → JacobianChartChange
def AdaptedChartCoverReduction : Prop := PolynomialComplementFacts → CommonChartDomainFacts → CharacterSpaceClosedEmbedding → ChartLocalHomeomorph → CompactLocalHomeoCover → GenericCharacterExtension →
  JacobianChartChange → AtlasPatchesExist
def HomogeneousRepresentationReduction : Prop := BoxEstimates → CombinedWeightProperties → AtlasPatchesExist → AtlasEtaleNormalized → EventualHomogeneousSpanExpansion
def LogFormsReduction : Prop := DerivationBasisFacts → MonomialChartModelExistence → CompatibleSectionExistence → UniformWeightedBound → MonomialJacobianValuation → GoodModelExistence → JacobianChartChange → AtlasPatchesExist →
  AtlasEtaleNormalized → EventualHomogeneousSpanExpansion → CanonicalityCondition → EnergyCorrectionEffective → DerivationValuationBound

structure ConeReductionInputs : Prop where
  smoothModelMonomial : Log2.ExistsModelForHomogeneousFamily
  regularity5 : ExistsDominatingTranscendenceBasisRatios
  cover : ExistsPeriodRepresentationWithDenominator
  exists_local_sheets_of_covering : RootMonodromy
  bounded : EvaluationBoundOfDomination
  card_weightLevel_sqrt_growth : polynomialGrowthRepresentation
  bound32 : DominationOfLinearCombinationBound

theorem log_forms_of_algebraic_inputs (h : ConeReductionInputs) (shiftDerivation : DerivationBasisFacts) (model : IntegralModelReduction) (away : PrincipalLocalizationFacts)
    (patchState : LocalizationTransferReduction) (ScaleData : FiniteLocalizationCover) (atlas : MonomialChartModelReduction) (two : JacobianRatioIntegrality) (glue : CompatibleSectionReduction)
    (presentation : SmoothPresentationOfDerivationBasisFacts) (hundred_le_lam : UniformWeightedBound) (frame : MonomialJacobianValuation) (points : PeriodEmbeddingFacts) (cover : PolynomialCoverReduction)
    (setup4 : DerivationCompatibilityReduction) (bounds2 : AffinePointBoundsReduction) (three_step_transfer : AffineCoverConditionReduction) (exists_derivation_adapted_chart : AdaptedChartExistenceReduction)
    (space : CharacterSpaceClosedEmbedding) (inverse : CoordinateLocalHomeomorphReduction) (finite : CompactLocalHomeoCover) (extend : GenericCharacterExtension)
    (projection : JacobianChartChangeReduction) (canonicalHeight7 : AdaptedChartCoverReduction) (CommonForm : AtlasEtaleNormalized) (form : HomogeneousRepresentationReduction)
    (forms2 : LogFormsReduction) (connected : PolynomialComplementFacts) (common : CommonChartDomainFacts) (comb : CombinedWeightProperties)
    (canonical : CanonicalityCondition) (additionLawsExistIff : BoxEstimates) (positive : EnergyCorrectionEffective) : DerivationValuationBound :=
  have hc := cover h.exists_local_sheets_of_covering points
  have hp := projection additionLawsExistIff common
  have hd := canonicalHeight7 connected common space (inverse (presentation shiftDerivation) space) finite extend hp
  forms2 shiftDerivation (atlas h.regularity5 shiftDerivation (model h.smoothModelMonomial) away (patchState away) ScaleData) (glue shiftDerivation away two) hundred_le_lam frame
    (exists_derivation_adapted_chart additionLawsExistIff h.cover points hc (setup4 points hc) (bounds2 h.bounded points)
      (three_step_transfer h.card_weightLevel_sqrt_growth h.bound32 points)) hp hd CommonForm (form additionLawsExistIff comb hd CommonForm) canonical positive

end ArithmeticCore.MilnorWood2.ArithmeticModel
