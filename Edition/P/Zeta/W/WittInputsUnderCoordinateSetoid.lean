/- Reading edition
Proves arithmetic budget inequalities and combines them to show that the coordinate setoid
construction preserves Witt polynomial input bounds, with an explicit positive constant in
the existence version.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WidePreimageInputPreservation
public import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusBounds3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem radius_and_error_nonneg {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : StructuralData w Γ}
    {R D o : ℝ} (h : HasUniformPathApproximation y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨AuxiliaryTheory.PrimeCoordinates.ForwardStep.IsRat.radius_nonneg3 hx, le_trans dist_nonneg hd⟩

private theorem pow_seven_mul_log_le {S S₁ δ : ℝ} (hr : TransferCertificate.ApproxRegime S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.hHundredLe7]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.hBase3]
  have hExpLogEighthPowEq : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have hExpLogEighthNonneg : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have hLogSLeEightExp : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have hSOneLeExp : S₁ ≤ Real.exp (Real.log S / 8) := by
    have hSOnePowLeExpPow : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [hExpLogEighthPowEq]; exact hr.hPowMulLe2
    exact (pow_le_pow_iff_left₀ hS₁ hExpLogEighthNonneg (by norm_num)).1 hSOnePowLeExpPow
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ hSOneLeExp 7) hLogSLeEightExp hLogSNonneg (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [hExpLogEighthPowEq]

private theorem one_le_log_upper_scale {S S₁ δ : ℝ} (hr : TransferCertificate.ApproxRegime S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem sum_segment_coefficients_le (β : ℝ) (r : ℕ) : ∑ l, (levelFraction β r l : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ 1 := by
    intro l
    unfold levelFraction
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (shiftedLevelCount β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : segmentDegree β r - (l : ℕ) + r ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
      exact_mod_cast this
  calc ∑ l, (levelFraction β r l : ℝ) ≤ ∑ _l : Fin (segmentDegree β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (segmentDegree β r : ℝ) + 1 := by simp


private theorem parameter_arith_bounds {ρ r' R s L δ S₁ scaleR W weightSum6 maxD σ ℓ o boxAverage : ℝ} (hTwoLeRho : 2 ≤ ρ) (hSumAddTwoLeRho : r' + 2 ≤ ρ)
    (hRNonneg4 : 0 ≤ r') (hSizePos2 : 0 ≤ R) (hs1 : 1 ≤ s) (hOneLeL4 : 1 ≤ L) (hDeltaLower3 : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ scaleR)
    (hWNonneg10 : 0 ≤ W) (hK : S₁ * W ≤ 8 * scaleR) (hSumNonneg8 : 0 ≤ weightSum6) (hSumLe38 : weightSum6 ≤ r' + 1) (hMaxNonneg : 0 ≤ maxD)
    (hRhoBound23 : ρ * (r' + 1) ^ 2 * maxD ≤ scaleR / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (hEllNonneg : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ boxAverage) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * maxD + (r' + 1) * W ≤ scaleR ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ weightSum6 * maxD + (r' + 1) * W ≤ scaleR / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (weightSum6 * maxD + (r' + 1) * W) + W + (r' + 2) * W ≤ scaleR / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (weightSum6 * maxD + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (scaleR / 10 ^ 8 - W) ∧
    ρ * (boxAverage * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (boxAverage * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, hOneLeL4]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have hTwoLeRhoMulRPrimeSucc : 2 ≤ ρ * (r' + 1) := by nlinarith only [hTwoLeRho, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have hScaledRhoProductLeSOne : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have hTwoLeRhoProduct : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [hTwoLeRho, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [hScaledRhoProductLeSOne, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have hRhoRPrimeSuccWBound : ρ * (r' + 1) * W ≤ 8 * scaleR / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP hWNonneg10, hK]
  have hRPrimeSuccWBound : (r' + 1) * W ≤ 8 * scaleR / 10 ^ 12 := by
    nlinarith only [hRhoRPrimeSuccWBound, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) hWNonneg10]
  have hWBound : W ≤ 8 * scaleR / 10 ^ 12 := by nlinarith only [hRPrimeSuccWBound, mul_nonneg hRNonneg4 hWNonneg10]
  have hRhoProductSmall : ρ * (weightSum6 * maxD) ≤ scaleR / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - weightSum6 := by nlinarith only [hSumLe38, hN1]
    nlinarith only [hRhoBound23, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) hMaxNonneg]
  have hProductSmall : weightSum6 * maxD ≤ scaleR / 10 ^ 10 := by
    nlinarith only [hRhoProductSmall, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) hSumNonneg8) hMaxNonneg]
  have hSuccProductSmall : (r' + 1) * maxD ≤ scaleR / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [hTwoLeRhoMulRPrimeSucc, hN1]
    nlinarith only [hRhoBound23, mul_nonneg h1 hMaxNonneg]
  have hSuccProductLeRhoProduct : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [hTwoLeRhoProduct, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have hSigmaEllBound : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ hEllNonneg (by nlinarith only [hN1, hs1])
  have hSigmaEllNonneg : 0 ≤ σ * ℓ := mul_nonneg (by linarith) hEllNonneg
  have hRhoSigmaEllBound : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [hSigmaEllBound, hSigmaEllNonneg, hTwoLeRho, mul_le_mul_of_nonneg_left hSigmaEllBound (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have hRhoDeltaLeOne : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hDeltaRPrimeSumBound : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, hSumAddTwoLeRho, hTwoLeRho, hN1]
  have hRhoSigmaSumBound : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have hRhoProductScaleEq : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have hRhoRPrimeSuccSLNonneg : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, hRhoProductScaleEq, hRhoSigmaEllBound, hRhoDeltaLeOne, hDeltaRPrimeSumBound, h4, h5, hRhoRPrimeSuccSLNonneg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hSuccProductLeRhoProduct, hScaledRhoProductLeSOne, hTwoLeRhoProduct]
  · linarith only [hSuccProductSmall, hRPrimeSuccWBound, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, hScaledRhoProductLeSOne, hTwoLeRhoProduct]
  · nlinarith only [hP, hTwoLeRho, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) hRNonneg4]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, hSuccProductLeRhoProduct, hScaledRhoProductLeSOne, hTwoLeRhoProduct]
  · linarith only [hProductSmall, hRPrimeSuccWBound, hSR]
  · linarith only [hRhoSigmaSumBound, hScaledRhoProductLeSOne, hTwoLeRhoProduct]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [hSumAddTwoLeRho, hTwoLeRho, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) hWNonneg10]
    have e : ρ * (weightSum6 * maxD + (r' + 1) * W) = ρ * (weightSum6 * maxD) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, hRhoProductSmall, hRhoRPrimeSuccWBound, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [hRhoSigmaSumBound, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [hSumAddTwoLeRho, hTwoLeRho, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) hWNonneg10]
    have e : ρ * (weightSum6 * maxD + (r' + 1) * W) = ρ * (weightSum6 * maxD) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (scaleR / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [hWBound, hSR])
    nlinarith only [h1, e, hRhoProductSmall, hRhoRPrimeSuccWBound, hSR, h2, hWBound]
  · have h1 : 0 ≤ ρ * (boxAverage * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) hDeltaLower3.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) hDeltaLower3.le
    nlinarith only [h1, h2, h3]

private theorem witt_inputs_coordinateSetoid {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o scaleR S₁ deltaR z : ℝ}
    (hnum : ParameterSet h η β r k₀) (hr : TransferCertificate.ApproxRegime scaleR S₁ deltaR) (hy : HasUniformPathApproximation y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (shiftedLevelCount β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((segmentDegree β r : ℝ) + 1) ≤ S₁)
    (hD : (shiftedLevelCount β r : ℝ) * ((segmentDegree β r : ℝ) + 1) ^ 2 * D ≤ scaleR / 10 ^ 10) (i : Fin 3) :
    HasUniformPathApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((segmentDegree β r : ℝ) + 1))
      (scaleR / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR)) := by
  obtain ⟨hSizePos2, hSecondBound⟩ := radius_and_error_nonneg hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.one_le_r
  have hWeightEq : (shiftedLevelCount β r : ℝ) = (segmentDegree β r : ℝ) + 2 * r := by simp [shiftedLevelCount]
  have hRNonneg4 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hTwoLeRho : (2 : ℝ) ≤ shiftedLevelCount β r := by rw [hWeightEq]; linarith
  have hRhoPos : (0 : ℝ) < shiftedLevelCount β r := by linarith
  have hSumAddTwoLeRho : (segmentDegree β r : ℝ) + 2 ≤ shiftedLevelCount β r := by rw [hWeightEq]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have hSOnePos : (0 : ℝ) < S₁ := by linarith
  have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hδ1 : deltaR ≤ 1 := hr.hInvLeOne
  have hOneLeL4 : 1 ≤ Real.log S₁ := one_le_log_upper_scale hr
  have hSR : 0 ≤ scaleR := by linarith [hr.hHundredLe7]
  have hWNonneg10 : 0 ≤ S₁ ^ 6 * Real.log scaleR := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.hHundredLe7]))
  have hK : S₁ * (S₁ ^ 6 * Real.log scaleR) ≤ 8 * scaleR := by
    have := pow_seven_mul_log_le hr
    calc S₁ * (S₁ ^ 6 * Real.log scaleR) = S₁ ^ 7 * Real.log scaleR := by ring
      _ ≤ 8 * scaleR := this
  have hCardMulZNonneg : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hSqrtCardMulZAddOneSq : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : HasUniformPathApproximation y R (max D 0) o := pathApprox_mono hy le_rfl (le_max_left D 0) le_rfl
  have hMaxNonneg : 0 ≤ max D 0 := le_max_right D 0
  have hRhoBound23 : (shiftedLevelCount β r : ℝ) * ((segmentDegree β r : ℝ) + 1) ^ 2 * max D 0 ≤ scaleR / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have hSumLe38 : ∑ l, (levelFraction β r l : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := sum_segment_coefficients_le β r
  have hSumNonneg8 : 0 ≤ ∑ l, (levelFraction β r l : ℝ) := Finset.sum_nonneg fun l _ => (levelFraction β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1 by
      nlinarith only [hCardMulZNonneg, mul_nonneg hCardMulZNonneg hRNonneg4])
    rwa [Real.sqrt_one] at this
  have hWeightedCardSqrtBound : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) ≤
      ((segmentDegree β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((segmentDegree β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hSqrtCardMulZAddOneSq]
    nlinarith only [mul_nonneg (mul_nonneg hRNonneg4 (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1)) hCardMulZNonneg, hRNonneg4]
  have hH : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) := by
      simp [GridParameters, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, hZeroStageSpec, -, -, -, -, -, -, -, -⟩ := parameter_arith_bounds (ℓ := 0) (o := o) hTwoLeRho hSumAddTwoLeRho hRNonneg4 hSizePos2 hs1 hOneLeL4 hDeltaLower3
    hδ1 hSR hWNonneg10 hK hSumNonneg8 hSumLe38 hMaxNonneg hRhoBound23 hC hWeightedCardSqrtBound hσ1 (by linarith) le_rfl hSecondBound hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) / deltaR) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / deltaR ≤ S₁ := (one_div_le hSOnePos hDeltaLower3).mp hr.lo_le2
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) / deltaR ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hZeroStageSpec h1 (by positivity) hSOnePos.le
    have h3 := Real.log_le_log (div_pos (by linarith) hDeltaLower3) h2
    rw [Real.log_mul hSOnePos.ne' hSOnePos.ne'] at h3
    linarith
  have hEllNonneg : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) * z + 1) / deltaR) := by
    have := Real.log_nonneg ((one_le_div hDeltaLower3).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, slotLabels, widthFactor, hPowerLower, hLowerBound, hC8Le, hAuxBound2, hStageGain, hConstant⟩ := parameter_arith_bounds (o := o) hTwoLeRho hSumAddTwoLeRho hRNonneg4 hSizePos2 hs1 hOneLeL4 hDeltaLower3
    hδ1 hSR hWNonneg10 hK hSumNonneg8 hSumLe38 hMaxNonneg hRhoBound23 hC hWeightedCardSqrtBound hσ1 hℓ hEllNonneg hSecondBound hsN
  have hw := ZetaTheory.SieveParams.WidePreimageInputs.widePreimage_preserves_inputs (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := smul_compatibility hr (shiftedLevelCount β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact slotLabels) (by linarith only [widthFactor])
    (by linarith only [hPowerLower]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := ZetaTheory.GradedFlag.wittInputs_pushed (q' := fun _ : GridParameters Φ β r => q') hr (some (threePoints i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [slotLabels, hWeightEq]) hσ1 hZeroStageSpec (by simpa using hH)
    (by push_cast; rw [← hWeightEq]; linarith only [hLowerBound]) (by linarith only [hC8Le]) h1
  push_cast at h2
  rw [← hWeightEq] at h2
  have h3 := smul_compatibility hr ((shiftedLevelCount β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((shiftedLevelCount β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [hLowerBound]) (by linarith only [hC8Le]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine pathApprox_mono h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ hRhoPos).2 hAuxBound2
    linarith
  · have := (inv_mul_le_iff₀ hRhoPos).2 hStageGain
    linarith
  · have := (inv_mul_le_iff₀ hRhoPos).2 hConstant
    linarith

theorem exists_const_witt_inputs : ∃ C : ℝ, 0 < C ∧ ∀ {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o scaleR S₁ deltaR z : ℝ}, ParameterSet h η β r k₀ → TransferCertificate.ApproxRegime scaleR S₁ deltaR → HasUniformPathApproximation y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ →
    shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 → ∀ i : Fin 3,
    HasUniformPathApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1))
      (scaleR / 10 ^ 8) (C * (Real.sqrt (segmentDegree β r + 1) * o + deltaR)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o scaleR S₁ deltaR z hnum hr hy hq hz hC hD i
  exact witt_inputs_coordinateSetoid y hnum hr hy hq hz hC hD i

end ZetaTheory.SieveParams.ModulusBounds3
