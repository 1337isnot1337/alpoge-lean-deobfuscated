/- Reading edition
Defines the remaining nested propositional hypothesis bundles, from projective charts and
chart rings through étale markings and coefficient transfer, ending with the descent
bundle.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.G.GeometricModelsOfMarkedCurveAtlases

namespace ArithmeticCore.Pipeline

structure HypProjectiveCharts : Prop extends HypFiniteAtlas where
  projective : Pipeline.VarietyChartAndMorphismExistence

structure HypChartRing : Prop extends HypProjectiveCharts where
  localData20 : Pipeline.NodalChartMarkedIdealCriterion

structure HypAtlasSpace : Prop extends HypChartRing where
  existsSystem : Pipeline.AtlasSpaceExistence

structure HypGeometricConnectedness : Prop extends HypAtlasSpace where
  geometricallyConnected : Pipeline.AtlasGeometricConnectedness

structure HypNodalDifferential : Prop extends HypGeometricConnectedness where
  existsChart2 : Pipeline.NodalDifferentialExistence

structure HypEtaleMarking : Prop extends HypNodalDifferential where
  existsProjection : Pipeline.EtaleMarkingExistence

structure HypLogAmple : Prop extends HypEtaleMarking where
  localData17 : Pipeline.LogAmplePresentation

structure HypModelRefinement : Prop extends HypLogAmple where
  existsSquare : Pipeline.MarkedCurveFiberRealization

structure HypUniformModelBounds : Prop extends HypModelRefinement where
  boundedTensor : Pipeline.UniformBoundedPlanePresentation

structure HypCoefficientTransfer : Prop extends HypUniformModelBounds where
  exists_local_bound2 : Pipeline.ValuationSpecializationProperties

structure HypSpecialization : Prop extends HypCoefficientTransfer where
  reduce : Pipeline.PlaneModelResidueRealization

structure HypGenericSequence : Prop extends HypSpecialization where
  generic2 : Pipeline.ModelValuationProperties

structure HypDescent : Prop extends HypGenericSequence where
  descend : Pipeline.SplitPairRelativeHeightBounds

end ArithmeticCore.Pipeline
