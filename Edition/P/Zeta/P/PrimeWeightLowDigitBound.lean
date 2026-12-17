/- Reading edition
Shows that under the parameter and scale conditions every prime in the selected set has
the inverse segment scale times the square root of its log prime error bound at most
the first low digit sum.
-/

module
public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.PrimeWeightBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile ZetaTheory.LayerDecomposition

theorem inv_weight_mul_sqrt_le_lowDigitSum : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc hN hR P hP
  have hThetaSqLe : Θ ^ 2 ≤ sc.T := hR.env.powerBound2
  have hTSqLeH : sc.T ^ 2 ≤ h := hR.env.threshold_le_half
  have hNLogYLe : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.secondUpperBound
  have hSegmentDegreeLeTheta : (segmentDegree β r : ℝ) ≤ Θ := hR.hSizeLeTheta
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ segmentDegree β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
      have := hN.betaPos
      positivity
    have : 1 ≤ segmentDegree β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold segmentDegree; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have hOneLeTheta : (1 : ℝ) ≤ Θ := hr1.trans hSegmentDegreeLeTheta
  have hPPos : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hNLogPLeTheta : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log hPPos hPLeY
    have hNNonneg : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ segmentDegree β r := by positivity
  have hErrLe : logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold logPrimeErrorBound
    have hA : (0 : ℝ) ≤ ((segmentDegree β r : ℝ) + 1) * (segmentDegree β r : ℝ) ^ 2 := by positivity
    have hB : ((segmentDegree β r : ℝ) + 1) * (segmentDegree β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (segmentDegree β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (segmentDegree β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 hSegmentDegreeLeTheta 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((segmentDegree β r : ℝ) + 1) * (segmentDegree β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((segmentDegree β r : ℝ) + 1) * (segmentDegree β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((segmentDegree β r : ℝ) + 1) * (segmentDegree β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left hNLogPLeTheta hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have hSqrtErrLe : Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ shiftedLevelCount β r := by
    unfold shiftedLevelCount; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < scaledHeight2 h * shiftedLevelCount β r := by unfold scaledHeight2; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scaledHeight2 h * shiftedLevelCount β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, segmentScale, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (scaledHeight2 h * shiftedLevelCount β r) := by
    unfold scaledHeight2; nlinarith
  rw [hcoe]
  have hTPos : 0 < sc.T := by linarith
  calc (3 * (scaledHeight2 h * shiftedLevelCount β r))⁻¹ * Real.sqrt (logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) hSqrtErrLe (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ hTPos (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
        unfold PrimePowerApproximation.lowDigitSum
        apply Real.rpow_le_rpow_of_exponent_le hOneLeT
        norm_num

end ZetaTheory.SieveParams.PrimeWeightBound
