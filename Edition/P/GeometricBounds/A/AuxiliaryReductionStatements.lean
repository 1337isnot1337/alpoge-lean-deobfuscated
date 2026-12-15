/- Reading edition
Defines the propositional reduction steps linking cell decompositions, scaling properties,
local model good reduction and curve pullback vanishing, and packages them into a
structure implying the marked height reduction inputs.
-/

import P.GeometricBounds.V.ValuationCriteriaAndGenusReduction

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open LaurentFiltrations

def CenteredGaussianFromCells : Prop := CellDecomposition → ReductionValuationExists

def ResiduePowersOfApproximationAndGaussian : Prop := CellDecomposition → ResidueApproximationAtSimpleRoot → ReductionValuationExists → ResiduePowersOfSmallCoordinates

def SystemScalingFromCells : Prop := CellDecomposition → ScaleStepCompatibility

def AuxiliaryEstimateOfCellDecomposition : Prop := CellDecomposition → AuxiliaryEstimate

def GenusBoxEstimatesReduction : Prop := CellDecomposition → ResiduePowersOfSmallCoordinates → ScaleStepCompatibility → AuxiliaryEstimate → GenusSystemBoxEstimates

def LocalModelGoodReductionStep : Prop := ArithmeticModel.FinitePlaceFacts → CellDecomposition → ScaleStepCompatibility → AuxiliaryEstimate → LocalReductionExists → SystemGoodReductionOfLocalModels

def PointBoundOfAuxiliaryAndGoodReduction : Prop := CellDecomposition → ScaleStepCompatibility → AuxiliaryEstimate → SystemGoodReductionOfLocalModels → MarkedHeightFromSystemHeights

def CurvePullbackVanishingStep : Prop := BoxEstimates → DiscAndPullbackCompatibility → CurvePullbackWeightVanishing

def BoundOfAuxiliaryAndPullbackVanishing : Prop := AuxiliaryEstimate → CurvePullbackWeightVanishing → WeightedFormFromModelEstimates

structure AuxiliaryParameterEstimates : Prop where
  hFieldInput3 : ResidueApproximationAtSimpleRoot
  centeredComb : CenteredGaussianFromCells
  maximal : ResiduePowersOfApproximationAndGaussian
  scalingProps : SystemScalingFromCells
  auxEstimate2 : AuxiliaryEstimateOfCellDecomposition
  hMaximalEstimate : GenusBoxEstimatesReduction
  localInput9 : LocalReductionExists
  hLocalAux13 : LocalModelGoodReductionStep
  hDerivedBound4 : PointBoundOfAuxiliaryAndGoodReduction
  pullbackVanishing : CurvePullbackVanishingStep
  hTableEstimate : BoundOfAuxiliaryAndPullbackVanishing
  hFinalInput8 : PointHeightFromSystemBounds

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates)
    (additionLawsExistIff : BoxEstimates)
    (curveInput3 : DiscAndPullbackCompatibility)
    (finitePlaceFacts : ArithmeticModel.FinitePlaceFacts)
    (cells : CellDecomposition) : MarkedHeightReductionInputs := by
  have hFieldInput3 : ResidueApproximationAtSimpleRoot := s.hFieldInput3
  have centeredComb : ReductionValuationExists := s.centeredComb cells
  have maximal : ResiduePowersOfSmallCoordinates := s.maximal cells hFieldInput3 centeredComb
  have scalingProps : ScaleStepCompatibility := s.scalingProps cells
  have auxEstimate2 : AuxiliaryEstimate := s.auxEstimate2 cells
  have hMaximalEstimate : GenusSystemBoxEstimates := s.hMaximalEstimate
    cells maximal scalingProps auxEstimate2
  have localInput9 : LocalReductionExists := s.localInput9
  have hLocalAux13 : SystemGoodReductionOfLocalModels := s.hLocalAux13
    finitePlaceFacts cells scalingProps auxEstimate2 localInput9
  have hDerivedBound4 : MarkedHeightFromSystemHeights := s.hDerivedBound4
    cells scalingProps auxEstimate2 hLocalAux13
  have pullbackVanishing : CurvePullbackWeightVanishing := s.pullbackVanishing additionLawsExistIff curveInput3
  have hTableEstimate : WeightedFormFromModelEstimates := s.hTableEstimate auxEstimate2 pullbackVanishing
  have hFinalInput8 : PointHeightFromSystemBounds := s.hFinalInput8
  exact ⟨hMaximalEstimate, hDerivedBound4, hTableEstimate, hFinalInput8⟩

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
