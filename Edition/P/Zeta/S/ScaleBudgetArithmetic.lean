/- Reading edition
Collects real-number budget inequalities for scale parameters, including S1⁷ log S ≤
S/10¹², layer weights at most one, and combined radius and box-scale bounds used in later
assembly steps.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.U.UnselectedFactorScaling
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ScaleBudgetLemmas

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

theorem pow_seven_mul_log_le_div {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have hS1Pos : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos hS1Pos 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos hS1Pos 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos hS1Pos 8)]; linarith
  have hSDecomp : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have hLogS2 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos hS1Pos 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt hS1Pos.le
  have hSqrtPos := Real.sqrt_pos.2 hS1Pos
  have hLogLeSqrt : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos hSqrtPos
    rw [Real.log_sqrt hS1Pos.le] at this
    linarith
  have hSqrtLarge : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left hSqrtLarge (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt hS1Pos.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left hLogLeSqrt hP0.le
  have hMulLe54 : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have hMulLe56 : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 hS1Pos).le
    linarith
  have hProdLe19 : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [hLogS2]
  nth_rewrite 2 [hSDecomp]
  linarith

theorem layerWeight_le_one (β : ℝ) (r : ℕ) (l : Fin (segmentDegree β r + 1)) : (levelFraction β r l : ℝ) ≤ 1 := by
  have h : ((segmentDegree β r - l + r : ℕ) : ℝ≥0) ≤ (shiftedLevelCount β r : ℝ≥0) := by
    exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ shiftedLevelCount β r by unfold shiftedLevelCount; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold levelFraction
  exact_mod_cast this

theorem sum_wide_coefficients_le (β : ℝ) (r : ℕ) : ∑ l, (levelFraction β r l : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => layerWeight_le_one β r l).trans ?_
  simp

theorem unselectedFactor_coordinate_bound {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : IntegralProjectivePoint) (q' : ℕ) [NeZero q'] (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) :
    familyNorm (coordinateSetoid (β := β) v q' Y) ≤ familyNorm Y := by
  have h1 := ZetaTheory.GradedFlag.unselectedFactor_pushed_le (w := w) (q := fun _ : GridParameters Φ β r => q) (q' := fun _ : GridParameters Φ β r => q')
    v (2 * r : ℝ≥0) (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) Y)
  rw [ZetaTheory.DefectVanishesOn.UnselectedFactorScaling.unselected_factor_smul] at h1
  unfold coordinateSetoid
  rw [ZetaTheory.DefectVanishesOn.UnselectedFactorScaling.unselected_factor_smul]
  have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by
    have : 0 < shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem scale_parameter_bounds2 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (hWNonneg14 : 0 ≤ W) (hWLe10 : W ≤ r' + 1) (hr : ApproxRegime S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have hrAux := hr.hBase3
  have hDeltaAux := hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hrProp := hr.hPowMulLe2
  have hS1Large := hr.hHundredLe7
  have hS1Pos : 0 < S₁ := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hS1Pos) hDeltaAux
  have hLogGeOne : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hS1Pos]; linarith [Real.exp_one_lt_d9]
  have hLogS2 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hNZNonneg : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with hAEq5
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hANonneg : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with hLiftEq
  have hALeLog : A ≤ A * Real.log S₁ := le_mul_of_one_le_right hANonneg hLogGeOne
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with hSumEq17
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hBSq : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have hBLe : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with hSigmaDef
  have hSigmaEq5 : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [hSigmaEq5]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have hSigmaLe : σ ≤ (r' + 1) * A := by rw [hSigmaEq5]; exact mul_le_mul_of_nonneg_right hBLe hANonneg
  have hOneLeProd : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hRhoLe : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hMulLeX : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have hSLarge2 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := pow_seven_mul_log_le_div hSLarge2 hrProp
  have hProdNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogS2
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hProdNonneg
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hProdNonneg
  have hMulLeS1 : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hProdNonneg
  have hBounds : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right hWLe10 hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have hMulLe55 : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have hRhoMono : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg hWNonneg14 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have hMulLe55 : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have hInvDeltaLe : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ hDeltaPos]; rw [div_le_iff₀ hS1Pos] at hDeltaAux; linarith
  have hAMulLe : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hSigmaLeS1 : σ ≤ S₁ := by linarith
  have hRatioLe : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul hSigmaLeS1 hInvDeltaLe (one_div_pos.mpr hDeltaPos).le hS1Pos.le
  have hLogRatioLe : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) hDeltaPos) hRatioLe
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hSigmaLog : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hSigmaLogLe : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right hSigmaLe (by linarith)
  have hLower8 : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hSigmaAux8 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have hMainLe : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left hSigmaAux8 (by linarith)
  have hRhoRLe : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have hRDeltaLe2 : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hR1LeX : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, hSigmaLeS1, by linarith, by linarith, by linarith, by linarith, hSigmaAux8⟩

theorem radius_budget_le {t K r' X B R δ o R₀ slack9 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (hRDeltaLe : R + δ ≤ X) (hSigmaAux8 : slack9 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * slack9 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hRDeltaLe (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hMulLe54 : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hMulLe56 : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hProdLe19 : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * slack9 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have hMulLeAbs2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem boxScale_div_le_bound {t K coeff11 B r' ν o δ R₀ weightSum7 logFactor3 boxScale mainTerm4 sumSq M ratio3 logTerm4 hLower8 : ℝ} (hThreeEq : hLower8 = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|coeff11| + 1) ≤ K) (hB : 1 ≤ B) (hBLower2 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (hIndexNonneg2 : 0 ≤ logFactor3) (hAux14 : 0 ≤ ratio3) (hRatioLe17 : ratio3 ≤ 7 / 5)
    (hLogNonnegR : 0 ≤ logTerm4) (hLogTermLe3 : logTerm4 ≤ 2 * Real.log (2 * R₀)) (hSumSqNonneg2 : 0 ≤ sumSq) (hMNonneg19 : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (hSumSqLe4 : sumSq ≤ 3 * M ^ 2)
    (hMainTermLe : mainTerm4 ≤ 3 * (t * (weightSum7 + (r' + 1) * logFactor3 + 3 * logFactor3)))
    (hF : boxScale ≤ mainTerm4 + coeff11 * hLower8 ^ 2 * ratio3 * sumSq + coeff11 * hLower8 * R₀ * logTerm4) :
    boxScale / (hLower8 * t) ≤ weightSum7 + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * logFactor3 := by
  subst hThreeEq
  have hTPos : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg coeff11]
  have hLogTwoRNonneg : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have hRNuNonneg : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hMLe : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self hMNonneg19 hMLe
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← hBLower2]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have hTSqNonneg : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) hRNuNonneg
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have hFourLe : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * logFactor3 * ((r' + 1) + 3) ≤ t * logFactor3 * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hIndexNonneg2)
  have f2 : coeff11 * (9 * ratio3 * sumSq) ≤ |coeff11| * (9 * ratio3 * sumSq) :=
    mul_le_mul_of_nonneg_right (le_abs_self coeff11) (mul_nonneg (mul_nonneg (by norm_num) hAux14) hSumSqNonneg2)
  have hMulLe54 : ratio3 * sumSq ≤ 7 / 5 * sumSq := mul_le_mul_of_nonneg_right hRatioLe17 hSumSqNonneg2
  have hMulLe56 : |coeff11| * (9 * ratio3 * sumSq) ≤ |coeff11| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hProdLe19 : 4574 * |coeff11| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg coeff11]) hTSqNonneg
  have hMulLeAbs2 : coeff11 * (3 * R₀ * logTerm4) ≤ |coeff11| * (3 * R₀ * logTerm4) :=
    mul_le_mul_of_nonneg_right (le_abs_self coeff11) (mul_nonneg (by linarith) hLogNonnegR)
  have hAbsLe : |coeff11| * (3 * R₀ * logTerm4) ≤ |coeff11| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogTermLe3 (by linarith)) (abs_nonneg _)
  have hSixLe : 6 * |coeff11| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg coeff11]) (mul_nonneg (by linarith) hLogTwoRNonneg)
  linarith

end ZetaTheory.SieveParams.ScaleBudgetLemmas
