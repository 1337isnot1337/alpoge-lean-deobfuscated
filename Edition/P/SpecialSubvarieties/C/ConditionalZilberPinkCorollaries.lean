/- Reading edition
Transfers the general Zilber–Pink bounds and inequality, mixed Shimura height statement
and companion conclusions under a common hypothesis.
-/

import P.SpecialSubvarieties.U.UniformModelBoundsAssembly

namespace ZilberPinkCorollaries
theorem general_statement : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.UniformExplicitBoundsForm := ZilberPinkAssembly4.general_statement
theorem general_companion : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.EffectiveImportedModelExistence := ZilberPinkAssembly4.general_companion
theorem importedMixedShimuraHeightsProof : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.EffectiveMixedShimuraModelForm := ZilberPinkAssembly4.importedMixedShimuraHeightsProof
theorem basic_companion : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.OrderedLevels := ZilberPinkAssembly4.basic_companion
theorem additional_statement : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.uniformBoundsForModels := ZilberPinkAssembly4.additional_statement
theorem additional_companion : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.AdmissibleCondition := ZilberPinkAssembly4.additional_companion
end ZilberPinkCorollaries
