/- Reading edition
Defines the intermediate implications connecting Laurent series, normalized basis changes,
and integral models, then assembles their conclusions into a single proposition.
-/

import P.GeometricBounds.F.FiltrationNormalizationAndReduction

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

structure FiltrationProperties : Prop where
  hBaseInput8 : UniqueAutoFromUniformizer
  base2 : ScaledAutoGroupoidProperties
  root : UniqueNormalizingAuto
  hReduce : BasisReduction
  move : Reduction5
  hMinimalVectors : FieldStructure
  relation : TwoElementRelation
  pair : Pair
  generate : Generate2
  hRelationData : StandardCoeffAbsBounds

structure CellDecomposition : Prop where
  polynomial_action : FiltrationProperties
  hSeriesAux2 : NormalizedBasisChangeProperties
  hSeriesEstimates : BasisChangePolynomialCriterion
  newton_power_sum_recurrence : FirstOrderNormalizationLift
  pullback_unique : DirectionalRigidity
  normalForm : UniqueNormalization
  hNormalFormData : FieldBasisChangeAndExtension
  exists_twisted_conj : PolynomialBounds2
  hExtensionData : FiniteNormalizedFamilyAfterExtension
  extensions : DVRCompletionAndRamification
  model : ImportedModel
  exists_dominated_localRing : SemistableReduction
  hWeightRelation2 : MainBounds
  hBoxAux4 : PowerConditionProperties
  simple_root_log_derivative_bound : SmoothPointCriterion
  hModelInput5 : IntegralClosureAndPointCriteria
  hModelEstimates : FiniteDiscriminantExistence
  hModelReduction : PointedCurveFiltrationModels
  hCellInput2 : SmoothDiskFromScaledCoefficients

def ScaledAutosFromUniformizer : Prop := UniqueAutoFromUniformizer → ScaledAutoGroupoidProperties

def RootFromScaledAutos : Prop := UniqueAutoFromUniformizer → ScaledAutoGroupoidProperties → UniqueNormalizingAuto

def BasisReductionFromScaledAutos : Prop := ScaledAutoGroupoidProperties → BasisReduction

def GapChangeFromBasisReduction : Prop := ScaledAutoGroupoidProperties → BasisReduction → Reduction5

def FieldStructureFromBasisReduction : Prop := BasisReduction → FieldStructure

def minimalVectorStep : Prop := BasisReduction → FieldStructure → TwoElementRelation

def GenerationFromPairRelations : Prop := BasisReduction → TwoElementRelation → Pair → Generate2

def StandardBoundsFromPairBounds : Prop := BasisReduction → TwoElementRelation → PairRelationCoeffBounds → StandardCoeffAbsBounds

def NormalizedChangesFromSeries : Prop := FiltrationProperties → NormalizedBasisChangeProperties

def PolynomialCriterionFromChanges : Prop := FiltrationProperties → NormalizedBasisChangeProperties → BasisChangePolynomialCriterion

def FirstOrderLiftFromSeries : Prop := FiltrationProperties → FirstOrderNormalizationLift

def MainImplication2 : Prop := FiltrationProperties → NormalizedBasisChangeProperties → FirstOrderNormalizationLift → DirectionalRigidity

def NormalFormFromBasisChanges : Prop := FiltrationProperties → NormalizedBasisChangeProperties → UniqueNormalization

def FieldExtensionFromNormalForm : Prop := FiltrationProperties → UniqueNormalization → FieldBasisChangeAndExtension

def CompleteLiftFromFirstOrderLift : Prop := FiltrationProperties → NormalizedBasisChangeProperties → BasisChangePolynomialCriterion → FirstOrderNormalizationLift → UniqueNormalization → PolynomialBounds2

def FiniteFamilyFromRigidity : Prop := FiltrationProperties → NormalizedBasisChangeProperties → BasisChangePolynomialCriterion → DirectionalRigidity → DualNumberLifting → FiniteNormalizedFamilyAfterExtension

def ImportedModelFromSeries : Prop := FiltrationProperties → ImportedModel

def WeightedBoundFromLocalModels : Prop := FiltrationProperties → NormalizedBasisChangeProperties → FieldBasisChangeAndExtension → PolynomialBounds2 → DVRCompletionAndRamification → ImportedModel → SemistableReduction

def MonomialLiftFromSeries : Prop := FiltrationProperties → MonomialLiftOfResiduePowers

def MainBoundsFromWeightedBound : Prop := FiltrationProperties → NormalizedBasisChangeProperties → FieldBasisChangeAndExtension → DVRCompletionAndRamification → ImportedModel → SemistableReduction → MonomialLiftOfResiduePowers → MainBounds

def PowerPropertiesFromSeries : Prop := FiltrationProperties → PowerConditionProperties

def PairAlgebraFromSeries : Prop := FiltrationProperties → SmoothPointCriterion

def IntegralClosureCriteriaFromSeries : Prop := FiltrationProperties → IntegralClosureAndPointCriteria

def DiscriminantFromPointCriteria : Prop := FiltrationProperties → SmoothPointCriterion → IntegralClosureAndPointCriteria → FiniteDiscriminantExistence

def PointedModelsFromNormalForm : Prop := FiltrationProperties → UniqueNormalization → FieldBasisChangeAndExtension → ImportedModel → IntegralClosureAndPointCriteria → PointedCurveFiltrationModels

def SmoothDiskFromSeries : Prop := FiltrationProperties → SmoothDiskFromScaledCoefficients

structure AuxiliaryParameterEstimates : Prop where
  hBaseInput8 : UniqueAutoFromUniformizer
  base2 : ScaledAutosFromUniformizer
  root : RootFromScaledAutos
  hReduce : BasisReductionFromScaledAutos
  move : GapChangeFromBasisReduction
  hMinimalVectors : FieldStructureFromBasisReduction
  relation : minimalVectorStep
  pair : Pair
  hPairInput4 : PairRelationCoeffBounds
  generate : GenerationFromPairRelations
  hRelationData : StandardBoundsFromPairBounds
  hSeriesAux2 : NormalizedChangesFromSeries
  hSeriesEstimates : PolynomialCriterionFromChanges
  newton_power_sum_recurrence : FirstOrderLiftFromSeries
  pullback_unique : MainImplication2
  normalForm : NormalFormFromBasisChanges
  hNormalFormData : FieldExtensionFromNormalForm
  exists_twisted_conj : CompleteLiftFromFirstOrderLift
  hPowTwentyOne : DualNumberLifting
  hExtensionData : FiniteFamilyFromRigidity
  extensions : DVRCompletionAndRamification
  model : ImportedModelFromSeries
  exists_dominated_localRing : WeightedBoundFromLocalModels
  exists_dualising_not_nodal : MonomialLiftFromSeries
  hWeightRelation2 : MainBoundsFromWeightedBound
  hBoxAux4 : PowerPropertiesFromSeries
  simple_root_log_derivative_bound : PairAlgebraFromSeries
  hModelInput5 : IntegralClosureCriteriaFromSeries
  hModelEstimates : DiscriminantFromPointCriteria
  hModelReduction : PointedModelsFromNormalForm
  hCellInput2 : SmoothDiskFromSeries

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) : CellDecomposition := by
  have hBaseInput8 : UniqueAutoFromUniformizer := s.hBaseInput8
  have base2 : ScaledAutoGroupoidProperties := s.base2 hBaseInput8
  have root : UniqueNormalizingAuto := s.root hBaseInput8 base2
  have hReduce : BasisReduction := s.hReduce base2
  have move : Reduction5 := s.move base2 hReduce
  have hMinimalVectors : FieldStructure := s.hMinimalVectors hReduce
  have relation : TwoElementRelation := s.relation hReduce hMinimalVectors
  have pair : Pair := s.pair
  have hPairInput4 : PairRelationCoeffBounds := s.hPairInput4
  have generate : Generate2 := s.generate hReduce relation pair
  have hRelationData : StandardCoeffAbsBounds := s.hRelationData hReduce relation hPairInput4
  have polynomial_action : FiltrationProperties :=
    ⟨hBaseInput8, base2, root, hReduce, move, hMinimalVectors, relation, pair, generate, hRelationData⟩
  have hSeriesAux2 : NormalizedBasisChangeProperties := s.hSeriesAux2 polynomial_action
  have hSeriesEstimates : BasisChangePolynomialCriterion := s.hSeriesEstimates polynomial_action hSeriesAux2
  have newton_power_sum_recurrence : FirstOrderNormalizationLift := s.newton_power_sum_recurrence polynomial_action
  have pullback_unique : DirectionalRigidity := s.pullback_unique polynomial_action hSeriesAux2 newton_power_sum_recurrence
  have normalForm : UniqueNormalization := s.normalForm polynomial_action hSeriesAux2
  have hNormalFormData : FieldBasisChangeAndExtension := s.hNormalFormData polynomial_action normalForm
  have exists_twisted_conj : PolynomialBounds2 := s.exists_twisted_conj
    polynomial_action hSeriesAux2 hSeriesEstimates newton_power_sum_recurrence normalForm
  have hPowTwentyOne : DualNumberLifting := s.hPowTwentyOne
  have hExtensionData : FiniteNormalizedFamilyAfterExtension := s.hExtensionData
    polynomial_action hSeriesAux2 hSeriesEstimates pullback_unique hPowTwentyOne
  have extensions : DVRCompletionAndRamification := s.extensions
  have model : ImportedModel := s.model polynomial_action
  have exists_dominated_localRing : SemistableReduction := s.exists_dominated_localRing
    polynomial_action hSeriesAux2 hNormalFormData exists_twisted_conj extensions model
  have exists_dualising_not_nodal : MonomialLiftOfResiduePowers := s.exists_dualising_not_nodal polynomial_action
  have hWeightRelation2 : MainBounds := s.hWeightRelation2
    polynomial_action hSeriesAux2 hNormalFormData extensions model exists_dominated_localRing exists_dualising_not_nodal
  have hBoxAux4 : PowerConditionProperties := s.hBoxAux4 polynomial_action
  have simple_root_log_derivative_bound : SmoothPointCriterion := s.simple_root_log_derivative_bound polynomial_action
  have hModelInput5 : IntegralClosureAndPointCriteria := s.hModelInput5 polynomial_action
  have hModelEstimates : FiniteDiscriminantExistence := s.hModelEstimates polynomial_action simple_root_log_derivative_bound hModelInput5
  have hModelReduction : PointedCurveFiltrationModels := s.hModelReduction
    polynomial_action normalForm hNormalFormData model hModelInput5
  have hCellInput2 : SmoothDiskFromScaledCoefficients := s.hCellInput2 polynomial_action
  have cells : CellDecomposition :=
    ⟨polynomial_action, hSeriesAux2, hSeriesEstimates, newton_power_sum_recurrence, pullback_unique, normalForm, hNormalFormData, exists_twisted_conj, hExtensionData, extensions,
      model, exists_dominated_localRing, hWeightRelation2, hBoxAux4, simple_root_log_derivative_bound, hModelInput5, hModelEstimates, hModelReduction, hCellInput2⟩
  exact cells

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
