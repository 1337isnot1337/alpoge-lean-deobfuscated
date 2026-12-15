/- Reading edition
Combines spec morphism centers, valuation point extension and smooth approximation to show
some local ring of a Néron model lies in any smooth valuation subalgebra.
-/

module
public import P.AbelianHeights.C.CenterOfSpecMorphism
public import P.AbelianHeights.V.ValuationPointsExtendOverModels
public import P.AbelianHeights.T.TensorLiftApproximationExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem neron_local_ring_contained : neronLocalRingContained :=
  neronLocalRingContained.of_sufficient_conditions3 neronLocalRingContained.center_from_spec_morphism neronLocalRingContained.valuation_point_extends
    (neronLocalRingContained.approximation_implies_extension neronLocalRingContained.smooth_approximation)

end ArithmeticCore.AbelianHeights2.Neron2
