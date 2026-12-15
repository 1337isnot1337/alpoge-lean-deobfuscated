/- Reading edition
Derives elementary power inequalities to bound the range and cardinality of the size grid
under spacing hypotheses and extracts dimension bounds from rule-system compatibility.
-/

import P.ExplicitBounds.M.ModularPrimePowerCongruence
import P.ExplicitBounds.W.WeightedMassBounds
import P.ExplicitBounds.S.StepApproximationParameterBounds
import P.ExplicitBounds.H.HeightAndExponentialParameterBounds
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.M.MidpointSplittingBlockDegree
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.G.GaussianTailEntropyEstimates
import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
import P.Auxiliary.R.ReductionDefectOfSupportFiltrations
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts
import P.Auxiliary.E.EventuallyNodeEvaluationBound
import P.Auxiliary.P.PrimeDefectBoundsForSupportFibers
import P.Auxiliary.E.EventuallyValuationPairingLowerBound
import P.Auxiliary.L.LocalHeightBoundsFromTruncatedPairings
import P.Auxiliary.G.GlobalBoundsForZeroEvaluationDefects
import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.E.EventuallyFourPointAbcBound
import P.Auxiliary.T.ThreeBranchReductionAndLocalDefects
import P.Auxiliary.R.RestrictedHeightEstimates
import P.Auxiliary.G.GeometricRowTowerDegreeBounds
import P.Auxiliary.E.EvaluationVolumeAndLaurentCorrections
import P.Auxiliary.D.DisjointPrimeFactorsWithBoundedRemainders
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.G.GaussianEvenMomentBounds
import P.Arithmetic.L.LiftedConstraintLatticeModel
import P.Arithmetic.E.ExistentialWitnessApplication
import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.CoordinateModels.E.EventualSpreadLevelWitnesses
import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.Auxiliary.D.DegreeTheoryExistence

noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E

private theorem eight_mul_sq_le_of_pow_le {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (hIndexJ : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := hIndexJ

private theorem four_hundred_mul_pow_le_cube {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem sizeGrid_range_and_card_bound {n b C Q : ℕ} {c₀ J t : ℝ} (hEventually17 : LargeScaleConditions n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ scaleSizes J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (scaleSizes J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQLeT : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have hIndexJ : 8 * t ^ 2 ≤ J := eight_mul_sq_le_of_pow_le (by linarith) hEventually17.hPowB
  have hJNonneg : 0 ≤ J := by linarith [hEventually17.hJLarge]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hDivPowTwelveLe : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJNonneg (by norm_num) h12
  have hDivPowThirteenLe : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJNonneg (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [scaleSizes, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold initialChainSize
      constructor <;> nlinarith
  · have hc : (scaleSizes J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => initialChainSize J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((scaleSizes J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (scaleSizes J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := four_hundred_mul_pow_le_cube hQ' ht

theorem compat_dim_and_scale_bounds {T : ArithmeticCore.RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hyp :
    LiftedConstraints.satisfiesStageHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hmLeCube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end ArithBounds.InfiniteDepthScaling
