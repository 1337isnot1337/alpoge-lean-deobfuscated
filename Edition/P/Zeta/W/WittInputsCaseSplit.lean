/- Reading edition
Combines arithmetic bounds with separate nonempty and empty index cases to show Witt
polynomial input bounds persist for coordinate setoid families, noting families on
subsingletons evaluate to zero.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WidePreimageInputPreservation
public import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation
public import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.FullBandAssembly

theorem pow_seven_log_le_two_mul {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have hTPos : 0 < t := by linarith
  have hTEighthPos : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le hTEighthPos hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) hTPos.le]; linarith
  have hLogSqrtLe : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogEqTwiceLogSqrt : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt hTPos.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt hTPos.le
  have hEightLogTLeT : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' hTEighthPos.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 hTEighthPos); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hEightLogTLeT (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem assembly_arith_bounds {a ρ rr R D' o scaleR S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (hOneLeRR : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ scaleR)
    (hDeltaLower3 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * scaleR) (hs : 1 ≤ s)
    (hSigmaNonneg7 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (hRhoProductLeSOne : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (hRhoSqDepthBound : ρ * (a + 1) ^ 2 * D' ≤ scaleR / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ scaleR ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ scaleR / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 + (a + 2) * P ≤ scaleR / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 + (a + 2) * P) + P ≤ scaleR / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have hOneLeAAddOne : 1 ≤ a + 1 := by linarith
  have hTwoLeRho : 2 ≤ ρ := by linarith
  have hAAddTwoLeRho : a + 2 ≤ ρ := by linarith
  have hRhoPos : 0 < ρ := by linarith
  have hRhoANonneg : 0 ≤ ρ * a := mul_nonneg hRhoPos.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have hRhoMulAAddOneBound : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hRhoMulAAddOnePBound : ρ * (a + 1) * P ≤ 2 * scaleR / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right hRhoMulAAddOneBound hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * scaleR / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have hAPNonneg : 0 ≤ a * P := mul_nonneg ha hP0
  have hMulPLeRhoMulP : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have hMulDLeRhoSqMulD : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have hWDLeAAddOneD : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have hSigmaLeSLMulAAddOne : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have hSigmaLBound : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have hOneLeProduct : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 hOneLeAAddOne
  have hSigmaLeRhoProduct : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hSigmaLBound (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hInvRhoLeOne : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvRhoNonneg : 0 ≤ ρ⁻¹ := inv_nonneg.2 hRhoPos.le
  have hAddTwoPLe : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) hRhoPos.le
    have h2 := mul_nonneg (mul_nonneg hRhoPos.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 + (a + 2) * P) ≤
        scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) hInvRhoLeOne
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ hRhoPos]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) hDeltaLower3
      linarith
    have := mul_nonneg ht ho
    linarith

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem witt_inputs_nonempty {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o scaleR S₁ deltaR z : ℝ}
    (hN : ParameterSet h η β r k₀) (hr : TransferCertificate.ApproxRegime scaleR S₁ deltaR) (hy : HasUniformPathApproximation y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (segmentDegree β r + 1) ≤ S₁)
    (hD : shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10) (i : Fin 3) :
    HasUniformPathApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1))
      (scaleR / 10 ^ 8) (10 ^ 12 * (Real.sqrt (segmentDegree β r + 1) * o + deltaR)) := by
  obtain ⟨X₀, -, -, hXZeroNondegenerate, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ hXZeroNondegenerate
  have hSizePos2 : 0 ≤ R := ForwardStep.IsRat.radius_nonneg3 hy₀
  have hONonneg : 0 ≤ o := dist_nonneg.trans hd₀
  have hCastEqWeightAddTwoR : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have ha0 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hS₁ := hr.hBase3
  have hSOnePos : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ scaleR := hr.hHundredLe7
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hSOnePos]; have := Real.exp_one_lt_d9; linarith
  have hLogSRNonneg : 0 ≤ Real.log scaleR := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log scaleR := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log scaleR) ≤ 2 * scaleR := by
    have := pow_seven_log_le_two_mul hS₁ hr.hPowMulLe2
    linarith [show S₁ * (S₁ ^ 6 * Real.log scaleR) = S₁ ^ 7 * Real.log scaleR by ring]
  have hδ1 := hr.hInvLeOne
  have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have hOneLeCardMulZ : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 hOneLeCardMulZ
  have hcard : (Fintype.card (GridParameters Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((segmentDegree β r : ℝ) + 1) := by
    simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((segmentDegree β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((segmentDegree β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((segmentDegree β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((segmentDegree β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (levelFraction β r l : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (segmentDegree β r + 1))), (levelFraction β r l : ℝ) ≤ 1 := by
      intro l _
      unfold levelFraction
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold shiftedLevelCount; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : HasUniformPathApproximation y R (max D 0) o := pathApprox_mono hy le_rfl (le_max_left _ _) le_rfl
  have hMaxDNonneg : 0 ≤ max D 0 := le_max_right _ _
  have hRhoSqDepthBound : (shiftedLevelCount β r : ℝ) * ((segmentDegree β r : ℝ) + 1) ^ 2 * max D 0 ≤ scaleR / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, auxConstant, widthFactor, hPowerLower, hLowerBound, hCEightLe, hPowerAux, hQPowBound, hQAux, hFactorAux, f1, f2, hCombined⟩ :=
    assembly_arith_bounds (W := ∑ l, (levelFraction β r l : ℝ)) (t := Real.sqrt ((segmentDegree β r : ℝ) + 1)) ha0 hCastEqWeightAddTwoR hr1 hSizePos2 hMaxDNonneg
      hONonneg (by linarith) hDeltaLower3.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS hRhoSqDepthBound hW
  have hMulRAddLe := mul_le_mul_of_nonneg_left (by linarith : R + deltaR ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1)
  have h1 := WidePreimageInputs.widePreimage_preserves_inputs (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := smul_compatibility hr (shiftedLevelCount β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact auxConstant) (by linarith [c1])
    (by linarith [widthFactor]) h1
  rw [NNReal.coe_natCast] at h2
  have hDoubleRadiusEstimate := pathApprox_mono (R' := 2 * ((shiftedLevelCount β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((segmentDegree β r : ℝ) + 1)))
    (D' := scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12) h2 (by linarith [hPowerLower])
    (by linarith [hLowerBound]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have hSigmaNonneg7 : 0 < Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z) / deltaR) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div hSigmaNonneg7.ne' hDeltaLower3.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log hSigmaNonneg7 hCEightLe
    have h2 : Real.log (1 / S₁) ≤ Real.log deltaR := Real.log_le_log (by positivity) hr.lo_le2
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((shiftedLevelCount β r : ℝ) + 1) * Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * z))
  have h3 := GradedFlag.wittInputs_pushed (q := fun _ : GridParameters Φ β r => q) (q' := fun _ : GridParameters Φ β r => q') hr
    (some (threePoints i)) (2 * r : ℝ≥0) (by rw [e2, ← hCastEqWeightAddTwoR]; exact auxConstant) hσ1 hCEightLe hH
    (by rw [e2, ← hCastEqWeightAddTwoR]; linarith [hPowerAux, hQPowBound]) (by linarith [hQAux]) hDoubleRadiusEstimate
  rw [e2, ← hCastEqWeightAddTwoR] at h3
  have hScaledRadiusEstimate := pathApprox_mono (R' := 123 * ((shiftedLevelCount β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((segmentDegree β r : ℝ) + 1)))
    (D' := scaleR / 10 ^ 10 + 4 * scaleR / 10 ^ 12 + ((segmentDegree β r : ℝ) + 2) * (S₁ ^ 6 * Real.log scaleR)) h3
    (by linarith [hPowerAux]) (by linarith) le_rfl
  have h4 := smul_compatibility hr ((shiftedLevelCount β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact hFactorAux)
    (by linarith [hQPowBound]) (by linarith [hQAux]) hScaledRadiusEstimate
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact pathApprox_mono h4 (by linarith [f1]) (by linarith [f2]) (by linarith [hCombined])

theorem subsingleton_Y_eq_zero {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : StructuralData w Γ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : Invariant2 (fun _ : SampleDomain => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : stabilizerProj (fun _ : SampleDomain => ()) (F.Y X) = F.Y X :=
    EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 hf (fun v _ => le_rfl) (inner_self _).ge
  rw [stabilizer_proj_const] at h1
  rw [← h1]
  exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (polar_of_mean_zero_of_dimensionProduct w.A.prod hm)

theorem witt_inputs_empty {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) {R D o scaleR S₁ deltaR z : ℝ}
    (hN : ParameterSet h η β r k₀) (hr : TransferCertificate.ApproxRegime scaleR S₁ deltaR) (hy : HasUniformPathApproximation y R D o)
    (hD : shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10) (i : Fin 3) :
    HasUniformPathApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1))
      (scaleR / 10 ^ 8) (10 ^ 12 * (Real.sqrt (segmentDegree β r + 1) * o + deltaR)) := by
  obtain ⟨X₀, -, -, hXZeroNondegenerate, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ hXZeroNondegenerate
  have hSizePos2 : 0 ≤ R := ForwardStep.IsRat.radius_nonneg3 hy₀
  have hONonneg : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := subsingleton_Y_eq_zero y X₀ hXZeroNondegenerate
  intro X hX
  rw [subsingleton_Y_eq_zero _ X hX]
  have hA : w.PathApproximation 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have ha0 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ shiftedLevelCount β r := by
    have : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.hBase3])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ scaleR := by linarith [hr.hHundredLe7]
  refine Setup2.PathApproximation.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ scaleR / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (shiftedLevelCount β r : ℝ) * ((segmentDegree β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : scaleR / 10 ^ 10 ≤ scaleR / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht hONonneg
    linarith [hr.lo_le2, show (0 : ℝ) < 1 / S₁ by have := hr.hBase3; positivity]

end ZetaTheory.SieveParams.FullBandAssembly
