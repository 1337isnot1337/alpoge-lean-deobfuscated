/- Reading edition
Combines the substitution, cut, small polynomial, tangent step, level growth, height gap
and ratio bound components into the rational extension descent statement.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly.RationalExtensions

theorem rationalExtension_of_components (sectionFamily_exists : BaseRelationFromZeroSubstitution) (cut : CoordinateEliminationFromRegularity) (small : EliminationCoeffNormBound) (step : ForwardStepReduction2)
    (levels : ExtensionLevelGrowth) (importedHeightGapProof : TerminalExtensionLevelBound) (controlledRatioField : RatioConstraintReduction) (forwardClosure : ExtensionSelectionFromForwardStep) (final : BoundedRationalExtensionReduction) : RationalExtensionReduction :=
  fun hEstimate reg above => final reg above (forwardClosure (step sectionFamily_exists (cut hEstimate) small) levels (controlledRatioField levels importedHeightGapProof))

end ArithmeticCore.V.AtlasAssembly.RationalExtensions
