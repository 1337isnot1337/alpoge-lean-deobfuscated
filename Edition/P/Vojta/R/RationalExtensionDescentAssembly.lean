/- Reading edition
Combines the substitution, cut, small polynomial, tangent step, level growth, height gap
and ratio bound components into the rational extension descent statement.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly.SubstMap

theorem rationalExtension_of_components (sectionFamily_exists : BaseRelationFromZeroSubstitution) (cut : CoordinateEliminationFromRegularity) (small : EliminationCoeffNormBound) (step : ForwardStepReduction2)
    (levels : ExtensionLevelGrowth) (importedHeightGapProof : TerminalExtensionLevelBound) (hRatioReduction : RatioConstraintReduction) (hExtensionSelection : ExtensionSelectionFromForwardStep) (final : BoundedRationalExtensionReduction) : RationalExtensionReduction :=
  fun cutData reg above => final reg above (hExtensionSelection (step sectionFamily_exists (cut cutData) small) levels (hRatioReduction levels importedHeightGapProof))

end ArithmeticCore.V.AtlasAssembly.SubstMap
