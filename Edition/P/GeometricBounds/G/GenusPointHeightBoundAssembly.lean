/- Reading edition
Combines analytic weight estimates, system approximations and height bounds to derive an
explicit Ackermann bound and the pointed curve height statement for arbitrary positive
error.
-/

import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds

namespace ArithmeticCore.MilnorWood2.Genus2
open Cone LaurentFiltrations

def WeightedFormFromModelEstimates : Prop := BoxEstimates → DiscAndPullbackCompatibility → CellDecomposition → ForAllMarkedSystems System.BoxEstimates → FiniteTypeValuationData → ModelGrowthFromLocalMap →
    TowerFromMarkedModelGrowth → MarkedMassEffectivityAndRigidity → ForAllMarkedSystems System.HasWeightedFormRepresentation

def PointHeightFromSystemBounds : Prop := ArithmeticModel.FinitePlaceFacts → ExistsBoundedSystem → ForAllMarkedSystems System.BoxEstimates → ForAllMarkedSystems System.Approximation3 →
    UniformConeHeightBound (fun s => ack 18 (s + 5)) → MarkedHeightFromSystemHeights → AckermannPointHeightBound ∧ CurveReductionHeightExists

theorem point_height_bounds_of_genus_inputs (additionLawsExistIff : BoxEstimates) (structureData4 : DiscAndPullbackCompatibility) (hFacts : ArithmeticModel.FinitePlaceFacts) (cells : CellDecomposition)
    (Lemmas2 : ExistsBoundedSystem) (hMaximalEstimate : ForAllMarkedSystems System.BoxEstimates) (finiteTypeData : FiniteTypeValuationData) (modelGrowth2 : ModelGrowthFromLocalMap)
    (expTower : TowerFromMarkedModelGrowth) (genus_bound_theorem : MarkedMassEffectivityAndRigidity) (weights : WeightedFormFromModelEstimates) (forms2 : SystemBoundFromWeightedForms)
    (height : UniformConeHeightBound fun s => ack 18 (s + 5)) (markedHeight : MarkedHeightFromSystemHeights) (last : PointHeightFromSystemBounds) :
    AckermannPointHeightBound ∧ CurveReductionHeightExists :=
  last hFacts Lemmas2 hMaximalEstimate (fun g S Q co cell hg h => forms2 Q (hMaximalEstimate g S Q co cell hg h)
    (weights additionLawsExistIff structureData4 cells hMaximalEstimate finiteTypeData modelGrowth2 expTower genus_bound_theorem g S Q co cell hg h)) height markedHeight

end ArithmeticCore.MilnorWood2.Genus2
