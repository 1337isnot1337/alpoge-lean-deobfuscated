/- Reading edition
Defines the propositional interfaces linking height estimates, root existence,
filtrations, normalization, basis changes and equations, bundles them in a record, and
chains them to obtain the final cell decomposition statement.
-/

import P.GeometricBounds.E.EffectiveFiltrationPolynomialSystems

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open LaurentFiltrations

def HeightToPairRelation : Prop := SeminormBoundRules → MonicPairRelationBounds

def HeightToLaurentRoot : Prop := SeminormBoundRules → LaurentRootExistenceAndBounds

def RecursiveFiltrationStep : Prop := FiltrationProperties → SeminormBoundRules → MonicPairRelationBounds → LaurentRootExistenceAndBounds → RecursiveFiltrationConstruction

def OrderBoundReduction : Prop := WeightedMatrixEigenvalueOrderBound → CombinedOrderBound

def UniversalFiltrationStep : Prop := FiltrationProperties → RecursiveFiltrationConstruction → UniversalStandardFiltration

def MonomialNormalizationStep : Prop := FiltrationProperties → SeminormBoundRules → MonomialNormalizationBound

def BasisChangeBoundStep : Prop := FiltrationProperties → SeminormBoundRules → BasisChangeCoefficientBounds

def IntegralClosureStep : Prop := CellDecomposition → MonicPairRelationBounds → IntegralClosureWitnessCriterion

def FormEquationStep : Prop := FiltrationProperties → PolynomialLiftAndDenominatorBounds → SeminormBoundRules → RecursiveFiltrationConstruction → CombinedOrderBound → FiniteStandardnessCriterion → BoundedFormEquations

def DiscriminantPolynomialStep : Prop := FiltrationProperties → PolynomialLiftAndDenominatorBounds → SeminormBoundRules → MonicPairRelationBounds → UniversalStandardFiltration → IntegralClosureWitnessCriterion →
    BoundedDiscriminantPolynomials

def BasisChangeEquationStep : Prop := CellDecomposition → PolynomialLiftAndDenominatorBounds → SeminormBoundRules → UniversalStandardFiltration → MonomialNormalizationBound → BasisChangeCoefficientBounds → BoundedBasisChangeEquations

def SystemBoundReduction2 : Prop := CellDecomposition → BoundedFormEquations → BoundedDiscriminantPolynomials → BoundedBasisChangeEquations → ExistsBoundedSystem

structure AuxiliaryParameterEstimates : Prop where
  base_estimates : PolynomialLiftAndDenominatorBounds
  hHeightScale4 : SeminormBoundRules
  hWittAux2 : HeightToPairRelation
  series_consequence : HeightToLaurentRoot
  stage_estimates : RecursiveFiltrationStep
  zero : WeightedMatrixEigenvalueOrderBound
  base_case2 : OrderBoundReduction
  trunc : FiniteStandardnessCriterion
  action_estimates : UniversalFiltrationStep
  series_action_bound : MonomialNormalizationStep
  series_action_aux : BasisChangeBoundStep
  cell_stage_estimates : IntegralClosureStep
  truncation_estimates : FormEquationStep
  stage_action_bound : DiscriminantPolynomialStep
  cell_estimates : BasisChangeEquationStep
  Lemmas2 : SystemBoundReduction2

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates)
    (order_zero_constant_coeff : FiltrationProperties)
    (cells : CellDecomposition) : ExistsBoundedSystem := by
  have base_estimates : PolynomialLiftAndDenominatorBounds := s.base_estimates
  have hHeightScale4 : SeminormBoundRules := s.hHeightScale4
  have hWittAux2 : MonicPairRelationBounds := s.hWittAux2 hHeightScale4
  have series_consequence : LaurentRootExistenceAndBounds := s.series_consequence hHeightScale4
  have stage_estimates : RecursiveFiltrationConstruction := s.stage_estimates
    order_zero_constant_coeff hHeightScale4 hWittAux2 series_consequence
  have zero : WeightedMatrixEigenvalueOrderBound := s.zero
  have base_case2 : CombinedOrderBound := s.base_case2 zero
  have trunc : FiniteStandardnessCriterion := s.trunc
  have action_estimates : UniversalStandardFiltration := s.action_estimates order_zero_constant_coeff stage_estimates
  have series_action_bound : MonomialNormalizationBound := s.series_action_bound order_zero_constant_coeff hHeightScale4
  have series_action_aux : BasisChangeCoefficientBounds := s.series_action_aux order_zero_constant_coeff hHeightScale4
  have cell_stage_estimates : IntegralClosureWitnessCriterion := s.cell_stage_estimates cells hWittAux2
  have truncation_estimates : BoundedFormEquations := s.truncation_estimates
    order_zero_constant_coeff base_estimates hHeightScale4 stage_estimates base_case2 trunc
  have stage_action_bound : BoundedDiscriminantPolynomials := s.stage_action_bound
    order_zero_constant_coeff base_estimates hHeightScale4 hWittAux2 action_estimates cell_stage_estimates
  have cell_estimates : BoundedBasisChangeEquations := s.cell_estimates
    cells base_estimates hHeightScale4 action_estimates series_action_bound series_action_aux
  have Lemmas2 : ExistsBoundedSystem := s.Lemmas2
    cells truncation_estimates stage_action_bound cell_estimates
  exact Lemmas2

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
