/- Reading edition
Combines joint and individual estimates for two weighted families under the supplied
approximation hypotheses and exceptional prime cardinality bound.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.JointEstimateCombination
open AuxiliaryTheory ArithmeticCore.E ArithmeticCore.E.DegreeCompatible MetricCone

theorem combine_joint_and_single_estimates : CenteredGramEstimateReduction := by
  intro _ _ hDFamily hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hFactorEq5 hEP2 hF hcard
  have h2 := (hDFamily S Z a b y y' e e' p m m' m'' hy hy' hFactorEq5 hEP2 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hmPrime : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hKParam : 0 ≤ S.levelBounds3 := by
    have hD : 0 ≤ S.Db := (d.D_nonneg hFactorEq5.1).trans hFactorEq5.2.2
    unfold FrobeniusData.levelBounds3
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.etaPos.le
  have hMean := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hDistY2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hProdBound : |y.mean2 * y'.mean2| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hMean hDistY2 (abs_nonneg _) ((abs_nonneg _).trans hMean)
  rw [Filtration2.inner_truncation (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hProdBound
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.JointEstimateCombination
