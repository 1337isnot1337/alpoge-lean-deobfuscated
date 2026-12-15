/- Reading edition
Bounds a quartic expression, the denominator controlling the stage threshold and the
counting factor by explicit powers of 2k + 2.
-/

import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.Arithmetic.G.GeometricScaleEvaluation
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.Arithmetic.C.CoordinateDepthBelowGlobalBound
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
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
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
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
import P.Arithmetic.T.ThetaClosedFormBounds

namespace ArithmeticCore.ConstantTuple2.LawApproximation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

section powers
variable {a k s : ℕ}

theorem quartic_sum_le_two_mul_add_two_pow_four (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem geometric_factor_le_pow (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := quartic_sum_le_two_mul_add_two_pow_four k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem stage_growth_factor_self_le_pow (hk : 1 ≤ k) (hs : s ≤ a) : baseSet2 k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * hEvalAux7 k) = 4 * (k : ℝ) ^ 4 := by unfold hEvalAux7; field_simp; ring
  have hc : growthScale k s 1 * hEvalAux7 k = 20 * (k : ℝ) ^ 2 * errorThreshold2 k s := by unfold errorThreshold2; field_simp
  have q := quartic_sum_le_two_mul_add_two_pow_four k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (geometric_factor_le_pow hk hs)
  unfold baseSet2
  rw [he, hc, theta_eq_inv_nat k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end ArithmeticCore.ConstantTuple2.LawApproximation
