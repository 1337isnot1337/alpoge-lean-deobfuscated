/- Reading edition
Defines a chain of propositional reduction steps, each assuming the foundational input
package and earlier statements, and yielding one intermediate result on valuations,
compositums, theta functions, or height bounds.
-/

module
public import P.AbelianHeights.S.SemistableTorsionDynamicsInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual

structure DistanceBounds : Prop where
  dual_foundation_step : Dual.TopFormBaseChange
  dual_foundation : Dual.TopFormCoordinates
  dual_foundation_pair : Dual.DifferentialTransfer
  dual_auxiliary : Dual.RealValuationExtension
  dual_auxiliary_step : Dual.ValuationExtension9
  dual_imported_fact : Dual.GaussValuationExtension
  dual_core_input : Dual.ScaledPointProperties
  dual_degree_input : Dual.GaussValuationPlace
  dual_height_input : Dual.SmoothPointUnitFactorization
  dual_core_degree_height : Dual.FrameCriteria
  dual_core_upgrade : Dual.GaussValuationFrame
  dual_core_refinement : Dual.ResidueFieldReduction
  dual_auxiliary_core : Dual.EmbeddingSeparation
  dual_core_package : Dual.sharpWitnessExists
  dual_auxiliary_package : Dual.IntegralSpecialization
  digits : Dual.WeightedSupportSystem
  dual_ackermann_core : Dual.DifferentialFrameExchange
  dual_core_closure : Dual.FrameLifting
  lift : Dual.Lift
  dual_auxiliary_height : Dual.Compositum2
  dual_lift_consequence : Dual.PrimeExtensionNormBound
  dual_lift_package : Dual.CompositumLocalNorm
  dual_foundation_bound : Dual.GaussResidueTranscendence
  dual_foundation_package : Dual.ProductNormSubmultiplicative
  dual_step_consequence : Dual.NormScalingInvariance
  dual_imported_table : Dual.DualSubgroupProperties
  dual_count_input : Dual.GaloisCorrespondence
  dual_cover_input : Dual.CompositumAutomorphisms
  dual_count_cover : Dual.FieldDescentFromHeights
  dual_cover_consequence : Dual.TranslationHeightComparison
  commutator : Dual.DualPairCompositum
  dual_assembly_input : Dual.RelativeIndexNormInequality
  dual_points_input : Dual.ModelNormCompat
  dual_points_foundation : Dual.ModelNormBaseChange
  dual_imported_points : Dual.ProductIndependence
  dual_points_pair : Dual.ProductModel
  dual_points_consequence : Dual.CompositumDescent
  dual_foundation_triple : Dual.EverywhereRegularClosure
  dual_auxiliary_reduction : Dual.AlgebraicValuationBasics
  dual_reduction_witness : Dual.BaseChangeCompositum
  dual_reduction_package : Dual.ExistsAbovePlace
  dual_points_reduction : Dual.ExistsBelowPlace
  dual_reduction_bound : Dual.FormIdealOrderBound
  dual_foundation_corollary : Dual.IntegralModelDescent
  dual_core_reduction : Dual.LocalChartIntegrality
  dual_imported_bound : Dual.FractionalIdealPowerBound
  dual_reduction_combo : Dual.LocalPowerBound
  compare : Dual.HeightComparison3
  dual_points_reduction_bound : Dual.RegularBaseChange
  dual_height_base : Dual.ComplexAutExtension
  dual_height_core : Dual.ThetaAnalyticFacts
  dual_height_imported : Dual.ThetaLabelFunctoriality
  dual_height_consequence : Dual.GenericThetaPointExists
  generic2 : Dual.ForGenericSequence
  dual_joint_package : Dual.PlaceResidueProperties
  dual_joint_upgrade : Dual.TranslationAutomorphisms
  dual_joint_imported : Dual.ThetaShiftCocycle
  dual_joint_assembly : Dual.ThetaLevelStructureExists
  dual_joint_regular : Dual.ThetaStructureHasLaw
  dual_joint_refined : Dual.GeometricDivisibilityAndTorsion
  dual_joint_count : Dual.GaloisLatticeCorrespondence
  dual_height_closure : Dual.DualPairForLattice
  dual_imported_gap : Dual.FieldOfDefinitionStatement
  dual_imported_jump : Dual.LinearlyDisjointOverQbar
  dual_joint_full : Dual.AbelianFunctionFieldInFixedField
  dual_joint_count_bound : Dual.CompositumStatement
  dual_height_jump : Dual.NumberFieldModelExists
  dual_span_cover : Dual.ExistsFormAtDivisibleLevels
  dual_points_triple : Dual.OptimalFormTransfer
  dual_reduction_extension : Dual.OptimalFormRegularModel
  dual_final_assembly : Dual.UniformizationEighthPowerNormBounds
  small : Dual.Small2

def ThetaHeightBoundExists : Prop := ∃ R C, ThetaHeightBoundForAbelian R C

def ShiftInvarianceStep : Prop :=
  DistanceBounds → PiMeasureBox → SupNormExtension → boundaryConsequencesStatement → FreeRing → valuationUniquenessStatement → ResidueEmbeddingExtension → IsShiftInvariant
def DirectionalRigidityFromChangeOfDerivations : Prop :=
  DistanceBounds → PiMeasureBox → boundaryConsequencesStatement → valuationUniquenessStatement → translationAutomorphismStatement → ChangeOfDerivations → ContractingTranslationDependence
def MultiplicationPeriodicPointsStep : Prop :=
  DistanceBounds → GenericPointCorrespondence → ExistsPeriodicGenericPoint → GenericFiberSpecialization → MultiplicationPeriodicPoints
def ResidueLiftStep : Prop :=
  DistanceBounds → MonogenicIntegrality → ValuationExtensionAndFiniteGeneration → ResidueEmbeddingExtension
def FrameStatement : Prop :=
  DistanceBounds → PiMeasureBox → ValuationExtensionAndFiniteGeneration → boundaryConsequencesStatement → FreeRing → valuationUniquenessStatement → valuationExtensionStatement → GaussUnitTransfer → translationAutomorphismStatement → PointDifferenceCriterion
def ProductFormPointsStep : Prop :=
  DistanceBounds → PiMeasureBox → GenericPointCorrespondence → ExistsDoubledOptimalForm → UniformizationGivesGroupLaw
def CompositumValuationStep : Prop :=
  DistanceBounds → CompositumDiscreteValuation
def BoundedDifferentialsStep : Prop :=
  DistanceBounds → MonogenicIntegrality → SupNormExtension → boundaryConsequencesStatement → FreeRing → BoundedDifferentials
def FrameTransferStep : Prop :=
  DistanceBounds → BoundedDifferentials → FrameTransfer
def CompositumConsequenceStep : Prop :=
  DistanceBounds → CompositumDiscreteValuation → UniformizedFormRescaling
def GaussCriterionStep : Prop :=
  DistanceBounds → CompositumFractionSpec → SupNormExtension
def CompositumFractionStep : Prop :=
  DistanceBounds → CompositumFractionSpec
def GenericSpecializationStep : Prop :=
  DistanceBounds → GenericFiberSpecialization
def TorsionPointBoundStep : Prop :=
  DistanceBounds → MultiplicationPeriodicPoints → ExistsPeriodicFrameValuation → TailControlledPoint → LocalFormNormBounds → InvariantValuationTripleFormBound → RegularFormAdmissibleBounds
def GaloisLabelStep : Prop :=
  DistanceBounds → GenericPointCorrespondence → isConvexCombo
def TranslationInvarianceFromDistanceBounds : Prop :=
  DistanceBounds → PiMeasureBox → translationAutomorphismStatement → BaseChangeCompatibility3
def RegularFormPlaceStep : Prop :=
  DistanceBounds → LocalFormNormBounds → RegularFormAtPlaces
def FiniteGenerationStep : Prop :=
  DistanceBounds → PiMeasureBox → translationAutomorphismStatement → FrameTransfer → CompositumDiscreteValuation → commonUniformizerStatement → UniformizedFormRescaling → formNormMaxClassStatement
def MonogenicIntegralityStep : Prop :=
  DistanceBounds → MonogenicIntegrality
def ValuationExtensionStep2 : Prop :=
  DistanceBounds → SupNormExtension → valuationExtensionStatement
def FreeRingStep : Prop :=
  DistanceBounds → MonogenicIntegrality → boundaryConsequencesStatement → FreeRing
def ValuationUniquenessStep : Prop :=
  DistanceBounds → FreeRing → valuationUniquenessStatement
def GaussSymmetryStep : Prop :=
  DistanceBounds → CompositumFractionSpec → boundaryConsequencesStatement
def GaussUnitTransferStep : Prop :=
  DistanceBounds → SupNormExtension → boundaryConsequencesStatement → FreeRing → GaussUnitTransfer
def ResiduePowersStep : Prop :=
  DistanceBounds → PiMeasureBox → ValuationExtensionAndFiniteGeneration → boundaryConsequencesStatement → FreeRing → valuationExtensionStatement → FrameTransfer → translationAutomorphismStatement → formNormMaxClassStatement →
  IsShiftInvariant → PointDifferenceCriterion → ContractingTranslationDependence → InvariantValuationTripleFormBound
def PadicEmbeddingStep : Prop :=
  DistanceBounds → ValuationFrameOfSmoothPlace
def GaloisTwistStep : Prop :=
  DistanceBounds → ValuationFrameOfSmoothPlace → finiteExtensionsStatement → ExistsPeriodicFrameValuation
def GenericPointsStep : Prop :=
  DistanceBounds → GenericPointCorrespondence
def EmbeddingRigidityStep : Prop :=
  DistanceBounds → PiMeasureBox → GenericPointCorrespondence → CompositumFractionSpec → GroupLawGivesPointBounds
def ThetaDoublingStep : Prop :=
  DistanceBounds → ThetaBlockDoubling
def ProductFormExistenceStep : Prop :=
  DistanceBounds → ThetaBlockDoubling → PiMeasureBox → ExistsDoubledOptimalForm
def TailControlledPointStep : Prop :=
  DistanceBounds → isConvexCombo → UniformizationGivesGroupLaw → GroupLawGivesPointBounds → BaseChangeCompatibility3 → ThetaHeightBoundExists → TailControlledPoint
def FormNormStep : Prop :=
  DistanceBounds → LocalFormNormBounds
def IdealNormStep : Prop :=
  DistanceBounds → IdealNormBound
def HeightComparisonStep : Prop :=
  DistanceBounds → FormIdealHeightFromDegree
def TranslationAutomorphismStep : Prop :=
  DistanceBounds → CompositumFractionSpec → PiMeasureBox → translationAutomorphismStatement
def RamificationModulusFromDistanceBounds : Prop :=
  DistanceBounds → StableUnderInertia
def DiscreteValuationExtensionStep : Prop :=
  DistanceBounds → CompositumDiscreteValuation → StableUnderInertia → commonUniformizerStatement
def CompositumExistenceStep : Prop :=
  DistanceBounds → CompositumFractionSpec → PiMeasureBox
def UnitBallGenerationStep : Prop :=
  DistanceBounds → MonogenicIntegrality → ValuationExtensionAndFiniteGeneration
def IterateContractionStep : Prop :=
  DistanceBounds → ChangeOfDerivations
def PlaceExistenceStep : Prop :=
  DistanceBounds → finiteExtensionsStatement
def PeriodicPointStep : Prop :=
  DistanceBounds → ExistsPeriodicGenericPoint
def DistanceBoundsReduction : Prop := DistanceBounds → RegularFormAdmissibleBounds → RegularFormAtPlaces → IdealNormBound → FormIdealHeightFromDegree → ModelDegreeBoundCriterion

end ArithmeticCore.AbelianHeights2.Semistable2
