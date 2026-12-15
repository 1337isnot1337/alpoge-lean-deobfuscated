/- Reading edition
Proves that for independent local variables of entropy at most T², scaled partition
elements add to the joint partition element, which also admits a path approximation with
parameters G/2, G²⁰.
-/

module
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.WittInputsSetup

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem partition_pair_add_and_approx (w : ZeroEstimates.Setup2) {Γ Γ' : Type} (V : SampleDomain → Γ) (V' : SampleDomain → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (hHeightLeFloor : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (hLamLowerBound : (lam : ℝ) ≤ G ^ 3) :
    lam • partitionValue w.A.toEquivariantModel V ⊞₂ lam • partitionValue w.A.toEquivariantModel V' = lam • partitionValue w.A.toEquivariantModel (pair2 V V') ∧
      w.PathApproximation (partitionValue w.A.toEquivariantModel (pair2 V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, smul_box]
  · have hTPos : (0 : ℝ) < T := by linarith
    have hHundredPowLeTPow : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have hHundredPowMulTLe : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hHundredPowLeTPow hTPos.le
    have hTPowLeSqrt : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have hGPos : 0 < G := by
      have := pow_pos hTPos 30; linarith
    have hSSqEqG : s ^ 2 = G := Real.sq_sqrt hGPos.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := hHundredPowMulTLe.trans hTPowLeSqrt
    have hTwoTLeG : 2 * T ≤ G := by nlinarith
    have hL : Loc (pair2 V V') := Loc.pair2 hV hV'
    have hHp : H (pair2 V V') ≤ (2  * T) ^ 2 := by
      have := joint_entropy_le_add hV hV'; nlinarith
    have hInvGFourthPos : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := exists_rat_near_partition  w.additionLawsExistIff hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) hInvGFourthPos hδ1 hHp
    have hLogRatioLeTenS : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right hTwoTLeG (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← hSSqEqG, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have hFortyTNonneg : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left hLogRatioLeTenS 1) hFortyTNonneg
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have hOneLeG : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ hOneLeG (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end ZetaTheory.IsAdmissibleZeta.WittInputsSetup
