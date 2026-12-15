/- Reading edition
Shows that increasing the base and level preserves membership in the germ’s local ring
together with the prescribed polynomial size bound.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements
public import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

theorem weighted_monotonicity : WeightedMonotonicity := fun _ _ 𝒢 _ _ _ _ _ hX hYSpec hL h =>
  𝒢.weightedSimplex_mono2 hX hYSpec hL h

end ArithmeticCore.V.AtlasAssembly
