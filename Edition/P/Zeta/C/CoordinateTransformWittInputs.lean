/- Reading edition
`witt_poly_inputs_coordinate_map` assumes `ApproxRegime S S₁ δ`, `1 ≤ r`, `1 ≤ σ`, `σ ≤ S₁`,
`Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤ σ ^ 2`, `(shiftedLevelCount β r : ℝ) ≤ S₁`, `R
≤ S₁`, and the stated `hR` and `hD` inequalities. From `HasUniformPathApproximation Y R D o`, it
proves `HasUniformPathApproximation (coordinateSetoid (β := β) v q' Y) (R + 40 * σ * (1 + Real.log
(σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S) (o + 6 * δ)`. Warning: `hWeightEq` states the
level-count identity `(shiftedLevelCount β r : ℝ) = (segmentDegree β r : ℝ) + 2 * r`, not a weight
equality.
-/

module

public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PushedFamilyProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleCoordinateInputs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem witt_poly_inputs_coordinate_map {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (v : IntegralProjectivePoint) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁)
    (hH : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤ σ ^ 2) (hShiftedLevelCountLeSOne : (shiftedLevelCount β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (shiftedLevelCount β r : ℝ) * R + 20 * ((shiftedLevelCount β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (shiftedLevelCount β r : ℝ) + 3 ≤ S₁)
    (hD : (shiftedLevelCount β r : ℝ) * D + ((shiftedLevelCount β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : HasUniformPathApproximation Y R D o) :
    HasUniformPathApproximation (coordinateSetoid (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.hInvLeOne
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by have := hr.hBase3; positivity) hr.lo_le2
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.hHundredLe7; positivity
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hWeightEq : (shiftedLevelCount β r : ℝ) = (segmentDegree β r : ℝ) + 2 * r := by simp [shiftedLevelCount]
  have hOneLeR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  rw [hWeightEq] at hShiftedLevelCountLeSOne hR hD
  have hDenomPos : (0 : ℝ) < (segmentDegree β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaPos]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have hRTermNonneg : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := smul_compatibility hr (shiftedLevelCount β r : ℝ≥0) (by simpa [hWeightEq] using hShiftedLevelCountLeSOne) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [hWeightEq] at h1
  have h2 := ZetaTheory.GradedFlag.wittInputs_pushed (q' := fun _ : GridParameters Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ hSigmaLeSOne hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := smul_compatibility hr ((shiftedLevelCount β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [hWeightEq]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 2 * r by linarith)
      linarith [hr.hBase3]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [hWeightEq] at h3
  refine pathApprox_mono h3 ?_ ?_ ?_
  · have key : ((segmentDegree β r : ℝ) + 2 * r) * R + δ + 20 * ((segmentDegree β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (segmentDegree β r : ℝ) + 2 ≤ ((segmentDegree β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 hDenomPos.le]
    have := (inv_mul_le_iff₀ hDenomPos).2 key
    nlinarith
  · have key : ((segmentDegree β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((segmentDegree β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((segmentDegree β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg hRhoNonneg hK]
    have := (inv_mul_le_iff₀ hDenomPos).2 key
    nlinarith
  · have key : ((segmentDegree β r : ℝ) + 2 * r) * o + δ + (2 * ((segmentDegree β r : ℝ) + 2 * r) + (segmentDegree β r : ℝ) + 3) * δ ≤
        ((segmentDegree β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 hDenomPos.le, mul_nonneg hRhoNonneg hDeltaPos.le]
    have := (inv_mul_le_iff₀ hDenomPos).2 key
    nlinarith

end ZetaTheory.SieveParams.WideScaleCoordinateInputs
