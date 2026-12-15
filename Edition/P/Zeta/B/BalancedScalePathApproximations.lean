/- Reading edition
Derives quantitative scale inequalities and uses them to control path approximations after
adding a weighted local partition element or projecting onto stabilizer fixed points.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.ModulusTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

structure ScaleConditions2 (S S₁ δ : ℝ) : Prop where
  hBase3 : 10 ^ 9 ≤ S₁
  hPowMulLe2 : S₁ ^ 8 ≤ S
  lo_le2 : 1 / (4 * S₁) ≤ δ
  hInvLeOne : δ ≤ 1
  output : ∃ ω : PrimeWeights2, S ^ 140 ≤ ω.Λ

namespace ScaleConditions2

variable {S S₁ δ : ℝ}

theorem pow_five_le (hr : ScaleConditions2 S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.hBase3]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.hPowMulLe2

theorem exists_generated_comparable (hr : ScaleConditions2 S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.hBase3
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.pow_five_le
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.lo_le2
  refine ⟨h1, hS, by linarith, hDeltaLower3, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.lo_le2
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.lo_le2
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem four_mul_pow_six_mul_log_le_half (hr : ScaleConditions2 S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have hRegularity := hr.hPowMulLe2
  have hp : 0 < S₁ ^ 8 := by positivity
  have hLogSUpper : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have hSOneSixthNonneg : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLogSUpper hSOneSixthNonneg
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end ScaleConditions2

theorem approx_add_smul_partition {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.PathApproximation x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : SampleDomain → Θ} (hDataZ : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (hEtaLe : η ≤ 1) :
    w.PathApproximation (x ⊞₂ ρ • partitionValue w.A.toEquivariantModel Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.output
  obtain ⟨h1, hFourMul, hS, hDeltaLower3, hinv, hOneLe23, hFinalRegBound⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have h5 := hr.pow_five_le
  have hδ1 := hr.hInvLeOne
  obtain ⟨s, hs, hSSpec, -⟩ := exists_rat_near_partition w.additionLawsExistIff hDataZ hσ hDeltaLower3 hδ1 hH
  have hRhoNonneg : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hSigmaDivDeltaBound : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ hDeltaLower3]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hDeltaLower3)).trans (by linarith)
  have hLogRatioNonneg : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  set upperThreshold := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hThresholdNonneg : 0 ≤ upperThreshold := by positivity
  have hThresholdUpper : upperThreshold ≤ 100 * S₁ ^ 3 := by
    have : upperThreshold ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hRhoMulThresholdUpper : ρ * upperThreshold ≤ 100 * S₁ ^ 4 := by
    calc ρ * upperThreshold ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ hThresholdUpper hThresholdNonneg (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have hRhoSigmaBound : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have hHundredMulSOneFourthLeS : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hSTenthLeLambda : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS hη hEtaLe (by linarith) (by linarith) (by linarith)
    (by linarith) hSTenthLeLambda hr' (IsRat.smul w.additionLawsExistIff hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upperThreshold = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have hLNonneg5 : 0 ≤ Real.log S := by linarith
    have hErrorBound16 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have hSOneSqLeFourth : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * upperThreshold + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul hSOneSqLeFourth hOneLe23 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * upperThreshold + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hLNonneg5
    nlinarith
  · show dist u (x ⊞₂ ρ • partitionValue w.A.toEquivariantModel Z) ≤ o + ρ * δ + η
    have e1 := MetricCone.dist_box_eq_of_compatible r (ρ • s) x (ρ • partitionValue w.A.toEquivariantModel Z)
    rw [MetricCone.dist_smul_smul] at e1
    have e2 := mul_le_mul_of_nonneg_left hSSpec hRhoNonneg
    have hDistTriangle := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • partitionValue w.A.toEquivariantModel Z)
    nlinarith

theorem approx_stabilizer_proj {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.PathApproximation x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (hEtaLe : η ≤ 1) :
    w.PathApproximation (stabilizerProj Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.output
  obtain ⟨h1, hFourMul, hS, -, -, hOneLe23, -⟩ := hr.exists_generated_comparable
  have hEtaPos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hOneLeEightMulSOneEta : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) hFourMul) hη
  have hS₁ := hr.hBase3
  have h5 := hr.pow_five_le
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ hEtaPos]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have hNPos : 0 < N := Nat.succ_pos _
  have hASqLeN : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have hNUpper : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have hErrorBound16 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have hHundredMulFourthLeFifth : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hFourthLeFifth : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hNLeS : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := exists_rat_near_projection w.additionLawsExistIff ω hS hinv hEtaLe (by linarith) hD hDataZ hr' hNPos hNLeS
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hASqLeN
  have hSqrtNPos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hNPos)
  have hAMulEtaEq : a * η = 2 * S₁ := by rw [ha]; field_simp
  have hTwoRDivSqrtNLeEta : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ hSqrtNPos]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have hLNonneg5 : 0 ≤ Real.log S := by linarith
    have hNMulRSuccBound : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul hNUpper (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNMulRSuccBound.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) hLNonneg5
    nlinarith
  · have e1 := ForwardStep.dist_stabilizerProj_le Z r x
    have e2 := dist_triangle u (stabilizerProj Z r) (stabilizerProj Z x)
    linarith

end ZetaTheory.TransferCertificate.ModulusTransfer
