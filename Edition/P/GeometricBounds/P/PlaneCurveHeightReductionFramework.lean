/- Reading edition
Defines the intermediate reductions linking discriminants, local branches, filtrations and
height estimates, then packages them to derive explicit bounds and almost everywhere good
reduction.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionInputs

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2.LaurentFiltrations

def DiscriminantExistenceReduction : Prop := PlaneIntersectionAndSyzygies → DeterminantIdealProperty → DiscriminantExists

def DiscriminantEstimateReduction : Prop := DiscriminantIdealSquareCriterion → DiscriminantCoeffBound

def NodalReductionFromIdealSquare : Prop := DiscriminantIdealSquareCriterion → NodalReductionOfDiscriminant

def BranchIntegralityFromIdealSquare : Prop := DiscriminantIdealSquareCriterion → BranchDifferentialIntegrality

def CurveAreaBoundReduction : Prop := PlaneIntersectionAndSyzygies → CurveAreaBound

def ComplexBranchBoundReduction : Prop := PlaneIntersectionAndSyzygies → CurveAreaBound → ComplexBranchDifferentialBound

def LaurentBranchesFromCells : Prop := CellDecomposition → LaurentBranchProperties

def LocalNormalizationFromBranches : Prop := LaurentBranchProperties → LocalPlaneBranchNormalization

def SmoothPrereqImplication : Prop := PlaneIntersectionAndSyzygies → DivisibilityOfBranchVanishing

def CechQuotientFromBranchDivisibility : Prop := LaurentBranchProperties → DivisibilityOfBranchVanishing → RegularFunctionBasisExists

def PlaneModelReduction2 : Prop := CellDecomposition → RegularFunctionBasisExists → PlaneModel2

def BranchNormalityReduction : Prop := CellDecomposition → LaurentBranchProperties → DivisibilityOfBranchVanishing → PlaneModel2 → BranchNormalityAndDenominators

def FiltrationSmoothnessFromCells : Prop := CellDecomposition → SmoothnessOfNormalFiltration

def FiltrationGoodReductionFromSmoothness : Prop := CellDecomposition → SmoothnessOfNormalFiltration → GoodReductionOfNormalFiltration

def GoodReductionFromFiltrations : Prop := CellDecomposition → GoodReductionOfNormalFiltration → GoodReductionAlmostEverywhere

def PointedCurveAssemblyReduction : Prop := CellDecomposition → LaurentBranchProperties → LocalPlaneBranchNormalization → PlaneModel2 → BranchNormalityAndDenominators → SmoothnessOfNormalFiltration → GoodReductionOfNormalFiltration →
    GlobalLaurentParametrization

def PlaneHeightFromLocalEstimates : Prop := ArithmeticModel.HeightBaseChange2 → ArithmeticModel.FinitePlaceFacts → DiscriminantExists → DiscriminantCoeffBound → NodalReductionOfDiscriminant →
    BranchDifferentialIntegrality → ComplexBranchDifferentialBound → GlobalLaurentParametrization → PlaneHeightOfPointHeight

def ExplicitBoundsReduction : Prop := PlaneHeightOfPointHeight → ExplicitBoundsAndTwoVarietyInputs

structure AuxiliaryParameterEstimates : Prop where
  planeSyzygies : PlaneIntersectionAndSyzygies
  bezoutIdentity2 : DeterminantIdealProperty
  discriminant : DiscriminantExistenceReduction
  squareCriterion : DiscriminantIdealSquareCriterion
  smooth2 : DiscriminantEstimateReduction
  nodal : NodalReductionFromIdealSquare
  curveData : BranchIntegralityFromIdealSquare
  lowDegreePacking : CurveAreaBoundReduction
  curveEstimate : ComplexBranchBoundReduction
  cellData2 : LaurentBranchesFromCells
  position : LocalNormalizationFromBranches
  kernel : SmoothPrereqImplication
  cech : CechQuotientFromBranchDivisibility
  planeModel : PlaneModelReduction2
  planeEstimate : BranchNormalityReduction
  smoothness : FiltrationSmoothnessFromCells
  goodReduction3 : FiltrationGoodReductionFromSmoothness
  good_reduction_almost_everywhere : GoodReductionFromFiltrations
  pointed : PointedCurveAssemblyReduction
  coneEstimate : PlaneHeightFromLocalEstimates
  effective_height_results : ExplicitBoundsReduction

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates)
    (hHeightInputs : ArithmeticModel.HeightBaseChange2)
    (hFinitePlace3 : ArithmeticModel.FinitePlaceFacts)
    (cells : CellDecomposition) : ExplicitBoundsAndTwoVarietyInputs ∧ GoodReductionAlmostEverywhere := by
  have planeSyzygies : PlaneIntersectionAndSyzygies := s.planeSyzygies
  have bezoutIdentity2 : DeterminantIdealProperty := s.bezoutIdentity2
  have discriminant : DiscriminantExists := s.discriminant planeSyzygies bezoutIdentity2
  have squareCriterion : DiscriminantIdealSquareCriterion := s.squareCriterion
  have smooth2 : DiscriminantCoeffBound := s.smooth2 squareCriterion
  have nodal : NodalReductionOfDiscriminant := s.nodal squareCriterion
  have curveData : BranchDifferentialIntegrality := s.curveData squareCriterion
  have lowDegreePacking : CurveAreaBound := s.lowDegreePacking planeSyzygies
  have curveEstimate : ComplexBranchDifferentialBound := s.curveEstimate planeSyzygies lowDegreePacking
  have cellData2 : LaurentBranchProperties := s.cellData2 cells
  have position : LocalPlaneBranchNormalization := s.position cellData2
  have kernel : DivisibilityOfBranchVanishing := s.kernel planeSyzygies
  have cech : RegularFunctionBasisExists := s.cech cellData2 kernel
  have planeModel : PlaneModel2 := s.planeModel cells cech
  have planeEstimate : BranchNormalityAndDenominators := s.planeEstimate
    cells cellData2 kernel planeModel
  have smoothness : SmoothnessOfNormalFiltration := s.smoothness cells
  have goodReduction3 : GoodReductionOfNormalFiltration := s.goodReduction3 cells smoothness
  have good_reduction_almost_everywhere : GoodReductionAlmostEverywhere := s.good_reduction_almost_everywhere cells goodReduction3
  have pointed : GlobalLaurentParametrization := s.pointed
    cells cellData2 position planeModel planeEstimate smoothness goodReduction3
  have coneEstimate : PlaneHeightOfPointHeight := s.coneEstimate
    hHeightInputs hFinitePlace3 discriminant smooth2 nodal curveData curveEstimate pointed
  have effective_height_results : ExplicitBoundsAndTwoVarietyInputs := s.effective_height_results coneEstimate
  exact ⟨effective_height_results, good_reduction_almost_everywhere⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
