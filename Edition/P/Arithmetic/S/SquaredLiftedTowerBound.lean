/- Reading edition
Defines a transformed bound by squaring the product of 10⁴k⁸ and one plus the original
function evaluated at 6a² and 1000k⁸.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.Arithmetic.G.GeometricScaleEvaluation
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.CoordinateModels.A.AdaptedGaussianFinitePlaces
import P.Arithmetic.P.PairedCoordinateGrowthScales
import P.CoordinateModels.W.WittLimitLatticeConstruction
import P.Auxiliary.P.PrimeWindowFilterAndProductPacking
import P.Auxiliary.L.LocalLawsAndBoxCouplings
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.Arithmetic.W.WittMultiplicationDimensionEstimate
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.S.StageSubmoduleDefinition
import P.Arithmetic.M.MonomialSupportSubmoduleMembership
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights
import P.Arithmetic.N.NullStageRecursionLemmas
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.Arithmetic.D.DegreeDependentCoefficientScaling
import P.Arithmetic.W.WittMatrixCoordinateSubstitution
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.Arithmetic.H.HouseEstimatesForBezoutBounds
import P.Arithmetic.H.HouseEstimatesForCoordinatePolynomials
import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.M.MonomialBoundsAndIntegralNorms
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate
import P.Arithmetic.H.HeightNormFormulaDuplicate
import P.Arithmetic.I.IdealPowerfulPartDecomposition
import P.Arithmetic.L.LogNormProductLemmasDuplicate
import P.Arithmetic.A.AuxiliaryVariableDepth
import P.Arithmetic.A.AuxiliaryTensorPowerPolynomials
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.S.SevenSlotEmbeddingControl
import P.Arithmetic.A.AuxiliaryWittPairConstruction
import P.Arithmetic.F.FourVariableWittWeightBound
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership
import P.Arithmetic.I.IteratedWeightedNullMembership
import P.Arithmetic.E.ExplicitUniformDimensionComparisonPart2
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.S.StageDimensionAndScaleBounds
import P.Arithmetic.S.ScaleApproximationImports
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.P.PowerFourGrowthOffsets
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity

namespace ArithmeticCore.TowerConstants2
open E HeightElimination

def squareEnvelope (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

end ArithmeticCore.TowerConstants2
