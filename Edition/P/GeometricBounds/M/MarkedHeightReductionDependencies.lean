/- Reading edition
Defines the implications linking arithmetic inputs to marked model and height estimates,
packages them together and derives the inputs for marked height reduction.
-/

import P.GeometricBounds.M.MarkedFiltrationArithmeticInterfaces

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

def FieldArithmeticReduction : Prop := StepBoundInputs → PointEvaluationProperties2

def IntegralRootLiftingReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → PointDescentOfIntegralMonicPoleValue

def PointRecurrenceReduction : Prop := StepBoundInputs → PointRecurrenceAndUniqueness

def MarkedBasisChangeReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → MarkedBasisChangeProperties

def IntegralSectionScalingReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → MarkedBasisChangeProperties → IntegralSectionAfterScaling

def MarkedSectionAndScalingReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → PointDescentOfIntegralMonicPoleValue → MarkedBasisChangeProperties → IntegralSectionAfterScaling → MarkedSectionAndScalingProperties

def BoundedPointEquationReduction : Prop := StepBoundInputs → PointRecurrenceAndUniqueness → BoundedPointEquations

def HeightTransferFromFieldArithmetic : Prop := StepBoundInputs → BoundedTransformedCoeffPolynomials

def MarkedFormEquationReduction : Prop := StepBoundInputs → BoundedPointEquations → BoundedMarkedFormEquations

def MarkedDiscriminantReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → BoundedMarkedDiscriminants

def MarkedSectionEquationReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → PointRecurrenceAndUniqueness → MarkedBasisChangeProperties → BoundedTransformedCoeffPolynomials → BoundedMarkedSectionEquations

def SystemBoundReduction : Prop := StepBoundInputs → MarkedBasisChangeProperties → BoundedMarkedFormEquations → BoundedMarkedDiscriminants → BoundedMarkedSectionEquations → ExistsBoundedSystem

def MarkedPresentationPropertyReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → MarkedBasisChangeProperties → ValuationSubringModelDescent

def MarkedSystemBoxReduction : Prop := StepBoundInputs → MarkedBasisChangeProperties → ValuationSubringModelDescent → MarkedSystemBoxEstimates

def GoodModelSystemConditionReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → MarkedBasisChangeProperties → ValuationSubringModelDescent → SystemConditionOfGoodModels

def AlgebraCharacterModelReduction : Prop := StepBoundInputs → PointEvaluationProperties2 → MarkedBasisChangeProperties → MarkedModelFromAlgebraCharacters

def SystemToMarkedHeightReduction : Prop := StepBoundInputs → MarkedBasisChangeProperties → ValuationSubringModelDescent → SystemConditionOfGoodModels → MarkedModelFromAlgebraCharacters → MarkedHeightFromSystemHeights

def WeightedFormEstimateReduction : Prop := StepBoundInputs → MarkedBasisChangeProperties → ValuationSubringModelDescent → WeightedFormFromModelEstimates

def UniformMarkedHeightReduction : Prop := StepBoundInputs → UniformMarkedHeightAssembly

structure AuxiliaryParameterEstimates : Prop where
  pointEval2 : FieldArithmeticReduction
  hInitial13 : IntegralRootLiftingReduction
  linear : PointRecurrenceReduction
  hStructure4 : MarkedBasisChangeReduction
  hStructureAux3 : IntegralSectionScalingReduction
  derived : MarkedSectionAndScalingReduction
  hLinearAux7 : BoundedPointEquationReduction
  transfer : HeightTransferFromFieldArithmetic
  hLinearConsequence : MarkedFormEquationReduction
  hCellAux : MarkedDiscriminantReduction
  hTransferAux3 : MarkedSectionEquationReduction
  Lemmas2 : SystemBoundReduction
  table : MarkedPresentationPropertyReduction
  hTableBound : MarkedSystemBoxReduction
  hTableAux : GoodModelSystemConditionReduction
  hStructureBound : AlgebraCharacterModelReduction
  hDerivedBound4 : SystemToMarkedHeightReduction
  hTableEstimate : WeightedFormEstimateReduction
  hBaseResult : UniformMarkedHeightReduction
  hIndependentResult : UnmarkedHeightFromMarkedHeight

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates)
    (field_arithmetic_inputs : StepBoundInputs) : MarkedHeightReductionInputs := by
  have pointEval2 : PointEvaluationProperties2 := s.pointEval2 field_arithmetic_inputs
  have hInitial13 : PointDescentOfIntegralMonicPoleValue := s.hInitial13 field_arithmetic_inputs pointEval2
  have linear : PointRecurrenceAndUniqueness := s.linear field_arithmetic_inputs
  have hStructure4 : MarkedBasisChangeProperties := s.hStructure4 field_arithmetic_inputs pointEval2
  have hStructureAux3 : IntegralSectionAfterScaling := s.hStructureAux3 field_arithmetic_inputs pointEval2 hStructure4
  have derived : MarkedSectionAndScalingProperties := s.derived
    field_arithmetic_inputs pointEval2 hInitial13 hStructure4 hStructureAux3
  have hLinearAux7 : BoundedPointEquations := s.hLinearAux7 field_arithmetic_inputs linear
  have transfer : BoundedTransformedCoeffPolynomials := s.transfer field_arithmetic_inputs
  have hLinearConsequence : BoundedMarkedFormEquations := s.hLinearConsequence field_arithmetic_inputs hLinearAux7
  have hCellAux : BoundedMarkedDiscriminants := s.hCellAux field_arithmetic_inputs pointEval2
  have hTransferAux3 : BoundedMarkedSectionEquations := s.hTransferAux3
    field_arithmetic_inputs pointEval2 linear hStructure4 transfer
  have Lemmas2 : ExistsBoundedSystem := s.Lemmas2
    field_arithmetic_inputs hStructure4 hLinearConsequence hCellAux hTransferAux3
  have table : ValuationSubringModelDescent := s.table field_arithmetic_inputs pointEval2 hStructure4
  have hTableBound : MarkedSystemBoxEstimates := s.hTableBound field_arithmetic_inputs hStructure4 table
  have hTableAux : SystemConditionOfGoodModels := s.hTableAux
    field_arithmetic_inputs pointEval2 hStructure4 table
  have hStructureBound : MarkedModelFromAlgebraCharacters := s.hStructureBound field_arithmetic_inputs pointEval2 hStructure4
  have hDerivedBound4 : MarkedHeightFromSystemHeights := s.hDerivedBound4
    field_arithmetic_inputs hStructure4 table hTableAux hStructureBound
  have hTableEstimate : WeightedFormFromModelEstimates := s.hTableEstimate field_arithmetic_inputs hStructure4 table
  have hBaseResult : UniformMarkedHeightAssembly := s.hBaseResult field_arithmetic_inputs
  have hIndependentResult : UnmarkedHeightFromMarkedHeight := s.hIndependentResult
  exact ⟨pointEval2, hStructure4, derived, table, Lemmas2, hTableBound, hDerivedBound4, hTableEstimate, hBaseResult, hIndependentResult⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
