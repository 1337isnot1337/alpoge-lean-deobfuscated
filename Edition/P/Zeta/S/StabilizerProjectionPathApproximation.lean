/- Reading edition
Path approximation for a stabilizer projection of a cone sum plus a partition element. Each
`x i` has mean zero and a path approximation with parameters `G`, `G`, and `e`. The hypotheses
include `100 ≤ T`, `1 ≤ P`, `P ^ 3 * T ^ 30 ≤ G`, `(Fintype.card ι : ℝ) ≤ T`, `H B' ≤ T ^ 2`,
and `e ≤ (P * T ^ 2)⁻¹`, with `Loc B'` and `Loc Z`. The conclusion is a path approximation of
`stabilizerProj Z (coneSum Finset.univ x ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B')`
with parameters `G ^ 5`, `G ^ 5`, and `P⁻¹`.

Warnings: `hDataZ` binds `Loc Z`. `hBadLe` bounds `sumErrorBound` by `2 * G ^ 3`. `hLogBound17` bounds `commonBound` by `4 * G ^ 3`. It is
not a logarithmic bound by itself. `additionLawsExistIff` is used as an input. No equivalence
is proved in this module.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
public import P.ZeroEstimates.R.RationalBoxSumApproximation
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.StabilizerProjectionApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem stabilizer_proj_box_sum_path_approx (w : ZeroEstimates.Setup2) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : SampleDomain → Γ) (Z : SampleDomain → Γ') (hB : Loc B') (hDataZ : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).mean2 = 0) (hx : ∀ i, w.PathApproximation (x i) G G e) :
    w.PathApproximation (stabilizerProj Z (coneSum Finset.univ x ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have hTFiveLarge : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hOneLeT)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hPTLeG : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have hTFiveMul : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have hCPTLeG : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C hCNonneg hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := hPTLeG
  have hTLePTPow : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity) hP0.le
  have hPTLePTPow : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 5 by norm_num)) hP0.le
  have hGLarge : 4000 * T ≤ G := by
    have := hCPTLeG 4000 (by norm_num) (by norm_num)
    linarith
  have hFourPTLeG : 4 * P * T ≤ G := by
    have := hCPTLeG 4 (by norm_num) (by norm_num)
    linarith
  have hGPos : 0 < G := by linarith
  have hGOne : 1 ≤ G := by linarith
  have hGHundred : 100 ≤ G := by linarith
  have hGrowth : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos hGPos k]
  have hGMono : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := hGrowth k; nlinarith [pow_pos hGPos k]
  have hTGLeGSq : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hGPos.le
  have hGLeTG : G ≤ T * G := le_mul_of_one_le_left hGPos.le hOneLeT
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have he0Pos : 0 < e₀ := by rw [he₀]; positivity
  have hDeltaPos : 0 < δ := by rw [hδ]; positivity
  have he0LeOne : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hOneLeT)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have hInvEZero : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, hKEqCardAddOne⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKEqCardAddOne]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [hKEqCardAddOne]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have hS1Pos : 0 < S₁ := by rw [hS₁]; positivity
  have hS1Le : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have hOneLeS1 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ he0Pos]
    linarith
  obtain ⟨sumErrorBound, hSumErrorBoundEq⟩ : ∃ sumErrorBound : ℝ, sumErrorBound = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have hLogLe : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, hInvEZero]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have hSumErrorBoundNonneg : 0 ≤ sumErrorBound := by
    rw [hSumErrorBoundEq]
    positivity
  have hBadLe : sumErrorBound ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := hGMono 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact hLogLe.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact hCPTLeG 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [hSumErrorBoundEq]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_log_weighting_of_window (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have hLeMaxA := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hLeMaxB := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hLeMaxC := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.weighted_box_sum_path_approx Finset.univ (N := K) (by rw [hKEqCardAddOne]; simp) (by rw [hKEqCardAddOne]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => Setup2.PathApproximation.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) hGOne hGPos.le he0Pos he0LeOne
    (by norm_num) hS₁ hLeMaxA).1
  simp only [one_smul] at hsum
  rw [← hSumErrorBoundEq] at hsum
  obtain ⟨y, hy, hyDist⟩ := hsum
  have hF := pathApprox_partitionElement w hB (N := T) (e := e₀) hOneLeT he0Pos he0LeOne hH
  obtain ⟨z, hz, hzDist⟩ := hF
  have hDivEq : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, hInvEZero]; ring
  have hDivEZeroLeG : 10 * T ^ 2 / e₀ ≤ G := by
    rw [hDivEq]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity)
      _ ≤ G := hCPTLeG 10 (by norm_num) (by norm_num)
  have hGBound : 2000 * (T + 1) ≤ G := by linarith
  have hGLeGPowFour : G ≤ G ^ 4 := le_self_pow₀ hGOne (by norm_num)
  have hGCubeLeFourth : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ hGOne (by norm_num)
  have hGCubeLeFourth2 : G ^ 3 ≤ G ^ 4 := hGMono 3
  have hGSqLeCube : G ^ 2 ≤ G ^ 3 := hGMono 2
  have hGLeSq : G ≤ G ^ 2 := by simpa using hGMono 1
  have hGCubeGrowth : 100 * G ^ 3 ≤ G ^ 4 := hGrowth 3
  have hS1LeGPow : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, hv, hMulAux, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := sumErrorBound) (B' := 2000 * (T + 1)) hS1LeGPow
    (by linarith)
    (by linarith) (by linarith) hLeMaxB hy hz
  obtain ⟨scaleFactor, hScaleFactorEq⟩ : ∃ scaleFactor : ℝ, scaleFactor = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨commonBound, hCommonBoundEq⟩ : ∃ commonBound : ℝ, commonBound = sumErrorBound + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← hScaleFactorEq, ← hCommonBoundEq] at hv
  have hDivTermNonneg : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have hRPos3 : 0 < scaleFactor := by rw [hScaleFactorEq]; linarith
  have hOneLeTG : 1 ≤ T * G := by nlinarith
  have hRLeTenTG : scaleFactor ≤ 10 * T * G := by rw [hScaleFactorEq]; linarith
  have hRAddOneLe : scaleFactor + 1 ≤ 11 * T * G := by linarith
  have hLogGLe : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hGPos).trans (by linarith)
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hGOne
  have hLogBound17 : commonBound ≤ 4 * G ^ 3 := by
    rw [hCommonBoundEq, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := hCPTLeG (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, hNEEq⟩ : ∃ NE : ℕ, NE = ⌈(4 * scaleFactor / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hSqLeNE : (4 * scaleFactor / δ) ^ 2 ≤ NE := by rw [hNEEq]; exact Nat.le_ceil _
  have hNEPos : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) hSqLeNE
    exact_mod_cast this
  have hq : 4 * scaleFactor / δ = 16 * P * T * scaleFactor := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have hNEUpper : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * scaleFactor / δ) ^ 2 + 1 := by rw [hNEEq]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * scaleFactor / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * scaleFactor) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ hOneLeT))
        (one_le_pow₀ hGOne)
    linarith
  have hGLarge2 : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have hNELeGPow : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := hNEUpper
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ hGOne (by norm_num)
  have hGFourLeFive : G ^ 4 ≤ G ^ 5 := hGMono 4
  have hGFourthGrowth : 100 * G ^ 4 ≤ G ^ 5 := hGrowth 4
  obtain ⟨w', hw', hwDist, -⟩ := exists_rat_near_projection w.additionLawsExistIff ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := scaleFactor) (B := commonBound) (by linarith) (by linarith) hDataZ hv hNEPos hNELeGPow one_pos le_rfl hLeMaxC
  have hsq : 4 * scaleFactor / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le hSqLeNE
  have hSqrtPos : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have hRatioLe : 2 * scaleFactor / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ hSqrtPos]
    have : 2 * scaleFactor = δ / 2 * (4 * scaleFactor / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (scaleFactor + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (scaleFactor + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) hRAddOneLe (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 hTPos.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : commonBound ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have hyDist2 : dist y (coneSum Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := hyDist
    have hzDist2 : dist z (partitionValue w.A.toEquivariantModel B') ≤ e₀ := hzDist
    have hvDist : dist v (y ⊞₂ z) ≤ δ := hMulAux
    have hDistProj : dist w' (stabilizerProj Z v) ≤ δ + 2 * scaleFactor / Real.sqrt NE := hwDist
    have hProjDist : dist (stabilizerProj Z v) (stabilizerProj Z (coneSum Finset.univ x ⊞₂ partitionValue w.A.toEquivariantModel B')) ≤
        dist v (coneSum Finset.univ x ⊞₂ partitionValue w.A.toEquivariantModel B') := AuxiliaryTheory.PrimeCoordinates.ForwardStep.dist_stabilizerProj_le Z _ _
    have hSumDist : dist (y ⊞₂ z) (coneSum Finset.univ x ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
        dist y (coneSum Finset.univ x) + dist z (partitionValue w.A.toEquivariantModel B') := MetricCone.dist_box_eq_of_compatible _ _ _ _
    have hTriangleV := dist_triangle v (y ⊞₂ z) (coneSum Finset.univ x ⊞₂ partitionValue w.A.toEquivariantModel B')
    have hTriangleW := dist_triangle w' (stabilizerProj Z v) (stabilizerProj Z (coneSum Finset.univ x ⊞₂ partitionValue w.A.toEquivariantModel B'))
    have hErrLe : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have hTE0 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 he0Pos.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, hTE0, h4]
    have hDeltaEq : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [hProjDist, hSumDist, hTriangleV, hTriangleW, hyDist2, hzDist2, hvDist, hDistProj, hRatioLe, hErrLe, hDeltaEq, hfin]

end ZetaTheory.IsAdmissibleZeta.StabilizerProjectionApproximation
