/- Reading edition
Packages the component propositions of the transfer argument into one structure and
derives the main statement from it by chaining the bundled implications.
-/

import P.ExplicitBounds.M.MasterGrowthBound

section

namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore ArithmeticCore.V.Vojta ProjectiveEstimates.LevelBounds

structure TransferComponents : Prop where
  valueData : QuotientSubstitutionBound
  inherit : QuotientVanishingTransfer
  cramer : CramerQuotientBound
  tangent : TangentBoundFromCramer
  natural : BoxExpressionNaturality
  sizes : UniversalBoxPolynomialBounds
  chartCondition : BoundedAgreementCount
  span : NonsingularRowSelection
  equations : SpecializedEquationTransfer
  modelData : NormalizedTangentTransfer
  modelConditions : BoxRatioTransfer
  values : RegularBoxQuotientBounds
  etale : LiftedSystemRegular
  model : QuotientSymbolTransfer
  gate : TransferComplexityGrowth
  etaleValues : RegularBoxTransfer

theorem main_of_components (t : TransferComponents) (bounded : PolynomialBoundProperties) : encodingReduction :=
  t.etaleValues t.etale (t.values (t.tangent bounded t.cramer) t.valueData t.natural t.sizes t.chartCondition)
      t.span t.chartCondition
    (t.model bounded t.inherit t.equations t.modelData t.modelConditions t.natural) t.gate

end ArithBounds.ProjectiveEstimates.TransferCertificate
