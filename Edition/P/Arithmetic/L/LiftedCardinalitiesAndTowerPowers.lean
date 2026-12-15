/- Reading edition
Bounds lifted index cardinalities by 6a² and shows that raising a quantity to an exponent
at most 2ʲ increases its tower parameter by j.
-/

import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.Arithmetic.G.GeometricScaleEvaluation
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.Arithmetic.C.CoordinateDepthBelowGlobalBound
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.S.StageSubmoduleDefinition
import P.Arithmetic.M.MonomialSupportSubmoduleMembership
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights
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
import P.Arithmetic.S.StageDimensionAndScaleBounds
import P.Arithmetic.P.PlainLimitScaleComparison
import P.Arithmetic.C.CenteredCoordinateApproximationProof
import P.Arithmetic.C.CoordinateUpdateGramEstimates
import P.Arithmetic.S.ScalePrimeLimitDataBounds
import P.Arithmetic.P.PlainLimitErrorAssembly
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.P.PowerFourGrowthOffsets
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity
import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.Arithmetic.E.ExtendedIndexSetupAndConstants
import P.Arithmetic.H.HomogenizationLawsProof
import P.Arithmetic.S.ScaledSubstitutionDegreeBounds
import P.Arithmetic.P.PivotFiltrationAndWittMulWeights
import P.Arithmetic.F.FrobeniusLiftHomogenizationReduction
import P.Arithmetic.W.WeightFiltrationProductBounds
import P.Arithmetic.S.SquaredLiftedTowerBound
import P.Arithmetic.S.ShiftedExponentialTowerBounds

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.TowerConstants2
open E AuxiliaryTheory MvPolynomial
open E.PositivelyHomogeneous

theorem card_indices_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ExtendedIndex2 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (RelationIndex κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ hSecondCoord k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have hKSqLeKEighth : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hALeSq : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hASqLe : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardLeSq : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hOneLeKPow : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [hSecondCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end ArithmeticCore.TowerConstants2

end

end

namespace ArithmeticCore.TowerConstants2
open E HeightElimination E.TowerArith

theorem imported_below_pow_of_le_two_pow {y c a b j : ℕ} (ha : ImportedBelow 0 y c a) (hb : b ≤ 2 ^ j) :
    ImportedBelow 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end ArithmeticCore.TowerConstants2
