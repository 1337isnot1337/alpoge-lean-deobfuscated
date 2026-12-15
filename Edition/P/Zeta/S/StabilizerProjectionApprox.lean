/- Reading edition
Shows the stabilizer projection of a shifted transfer output plus a partition element
admits a path approximation with parameters G¹⁰, G¹⁰ and 1/T.
-/

module

public import P.Zeta.P.ProductCompatibilityRescaling
public import P.ZeroEstimates.R.RationalBoxSumApproximation
public import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
public import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.StabilizerProjection

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem stabilizer_projection_pathApprox (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (hLogBound28 : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.VanishingWeights s Q₀ a) (B₀ : SampleDomain → ZMod Q₀) (X : SampleDomain → ZMod q) (hBX : Uniform2 (pair2 B₀ X)) :
    w.PathApproximation (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := nondegenerate_pair_iff.1 hBX
  have hV : Uniform2 (shift2 B₀ (lift2 X)) :=
    (Indep.shearMatrix hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with hTEq4
  set G := s.G with hGEq2
  have hT : 100 ≤ T := s.hundred_le_T
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hTPowTwentySplit : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have hHundredPowLeTPow : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have hTLeG : T ≤ G := le_trans (le_self_pow₀ hOneLeT (by norm_num)) hG
  have hGPos : 0 < G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hScaledCubeLeG : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hHundredPowLeTPow) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, hTPowTwentySplit, hG]
  have hTenPowThirtySixLeG : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, hScaledCubeLeG]
  obtain ⟨y₀, hy₀, hyApprox⟩ := J₀.approx _ hV
  have hEntropyBZeroLeTSq : H B₀ ≤ T ^ 2 := by
    rw [Uniform2.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right hOneLeT hTPos.le
    have e : T ^ 2 = T * T := by ring
    linarith only [hLogBound28, h, e, hTPos]
  have hDeltaPos : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, hsZeroBound, -⟩ := exists_rat_near_partition w.additionLawsExistIff hB.1 (σ := T) (δ := 1 / (10 * T)) hOneLeT hDeltaPos hδ1 hEntropyBZeroLeTSq
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ hOneLeG
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [hTenPowThirtySixLeG]
      _ ≤ G ^ 8 := le_self_pow₀ hOneLeG (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_log_weighting_of_window hxw
  have hLogTDivDeltaLe : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have hLogTDivDeltaNonneg : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have hROneNonneg : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hROneLeG : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTLeCube3 : T ≤ T ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [hTLeCube3, pow_pos hTPos 3]
    linarith only [h1, h2, hScaledCubeLeG]
  have hBOneLeG : B₁ ≤ G := by
    have hTLeCube3 : T ≤ T ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [hTLeCube3, hOneLeT]
    rw [hB₁]; linarith only [this, hScaledCubeLeG]
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hTenGLeGSq : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [hTenPowThirtySixLeG]) hGPos.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [hTenGLeGSq, hTenPowThirtySixLeG]
  have hInvGSqLe2 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hTenGLeGSq, hTLeG])
  have hGSqPowTenLeLambda : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hOneLeG (by norm_num)
  obtain ⟨w₁, hw₁, hwOneBound, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS2 hInvGSqLe2 hδ1 hGLeSq (hROneLeG.trans hGLeSq) hGLeSq
    (hBOneLeG.trans hGLeSq) hGSqPowTenLeLambda hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have hDeltaLeOne : 1 / (10 * T) ≤ 1 := hδ1
  have hLogGLeG : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hGPos]
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  have hGLeRTwo : G ≤ R₂ := by rw [hR₂]; linarith
  have hRTwoLe : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have hBTwoLeCube : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have hLogGSqNonneg : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl hLogGSqNonneg (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hTenPowThirtySixLeG (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [hTenGLeGSq, pow_pos hGPos 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, hBOneLeG]
  have hRTwoPos : 0 < R₂ := by linarith
  have hScaledRTwoTSqPos : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have hNPos : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 hScaledRTwoTSqPos
  have hScaledRTwoTSqLeN : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hNLeScaledGFourth : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one hScaledRTwoTSqPos.le
    have hScaledRTwoTLe : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRTwoLe (by norm_num)) hTLeG hTPos.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hScaledRTwoTLe.trans h2b.le) 2
    have hScaledGSqSquaredEq : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ hOneLeG
    linarith
  have hGFourthMulFourthEq : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have hGFourthLower : (10 : ℝ) ^ 36 ≤ G ^ 4 := hTenPowThirtySixLeG.trans (le_self_pow₀ hOneLeG (by norm_num))
  have hGLeEighth : G ≤ G ^ 8 := le_self_pow₀ hOneLeG (by norm_num)
  have hGSqLeEighth : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ hOneLeG (by norm_num)
  have hHundredLeGEighth : (100 : ℝ) ≤ G ^ 8 := by linarith only [hGLeEighth, hTenPowThirtySixLeG]
  have hInvGEighthLe : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hTenGLeGSq, hGSqLeEighth, hTLeG])
  have hRTwoLeEighth : R₂ ≤ G ^ 8 := by linarith only [hRTwoLe, hTenGLeGSq, hGSqLeEighth, hGPos]
  have hBTwoLeEighth : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ hOneLeG (by norm_num)
    linarith
  have hNLeGEighth : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [hGFourthLower])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, hGFourthMulFourthEq, hNLeScaledGFourth]
  obtain ⟨w₂, hw₂, hwTwoBound, -⟩ := exists_rat_near_projection w.additionLawsExistIff ω hHundredLeGEighth hInvGEighthLe hδ1 hRTwoLeEighth hBTwoLeEighth hX.1 hw₁ hNPos hNLeGEighth
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ hOneLeG (by norm_num)
    linarith only [h1, hTenGLeGSq, hOneLeG, hRTwoLe, hDeltaLeOne]
  · have hLogGEighthLeEightG : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have hLogGEighthNonneg : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have hScaledNRLogLe : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB hLogGEighthLeEightG hLogGEighthNonneg (by positivity)
    have hScaledProductEqGSixth : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have hScaledGSixthLeGTenth : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) hGFourthLower) (by positivity)
    have hGCubeLeGSixth : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have hOneLeGSixth : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ hOneLeG
    linarith only [hScaledNRLogLe, hScaledProductEqGSixth, hScaledGSixthLeGTenth, hGCubeLeGSixth, hBTwoLeCube, hOneLeGSixth]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt hScaledRTwoTSqLeN
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (stabilizerProj X w₁) (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) ≤
        dist w₁ (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) := ForwardStep.dist_stabilizerProj_le X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)
    have hShiftPartitionEstimate := MetricCone.dist_box_eq_of_compatible y₀ s₀ (J₀.Y (shift2 B₀ (lift2 X))) (partitionValue w.A.toEquivariantModel B₀)
    have hProjDistTriangle := dist_triangle w₂ (stabilizerProj X w₁) (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀))
    have hELeInvHundredT : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT hTPos.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 hTPos
      linarith only [ht]
    linarith only [hwTwoBound, hq, d2, d3, hShiftPartitionEstimate, hProjDistTriangle, hwOneBound, hyApprox, hsZeroBound, hELeInvHundredT, hsum]

end ZetaTheory.StabilizerProjection
