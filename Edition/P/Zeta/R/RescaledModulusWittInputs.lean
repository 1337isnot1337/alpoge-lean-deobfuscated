/- Reading edition
Establishes the Witt polynomial input conditions for the rescaled modulus change with
parameters 10R + Θᶜ, 10(D + Tᶜ), and 10o + T⁻⁰·⁹.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

set_option maxHeartbeats 800000 in
theorem wittPolynomialInputs_of_stage (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    HasUniformPathApproximation (rescaledModulusChange q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTNeZero : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have hThetaGeOne : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have hThetaPowLeT : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hThetaGeOne hk).trans hy.step.pow_le
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 hc1
  have hThetaFourthLeT : Θ ^ 4 ≤ sc.T := hThetaPowLeT 4 (by omega)
  have hTPowLeTPowC : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ hOneLeT hk
  have hh : sc.T ≤ h := by
    have := hy.scale9.hPowLeH
    exact (by simpa using hTPowLeTPowC 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have hHGeOne : (1 : ℝ) ≤ h := by linarith
  have hHTGeHundred : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by linarith
  have hHundredPowFiveLeT : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (hThetaPowLeT 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have hTLarge : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at hHundredPowFiveLeT ⊢; linarith
  have hTSqLe : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with hOneLePairDegree
  have hTNegRpowPos : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hInvTLeNegRpow : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hTNegRpowLeOne : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hDeltaLeOne : δ' ≤ 1 := by rw [hOneLePairDegree]; linarith
  have hDeltaNonneg : 0 ≤ δ' := by rw [hOneLePairDegree]; positivity
  have hThreeHundredTLe : 300 * sc.T ≤ h * sc.T := by nlinarith
  have hPowEightLe : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) hThreeHundredTLe 8
  have hHTPowEightLeNine : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ hOneLeHT (by norm_num)
  have hSLower : (300 * sc.T) ^ 8 ≤ S := hPowEightLe.trans hHTPowEightLeNine
  have hParams : ApproxRegime S S₁ δ' := by
    refine ⟨?_, ?_, ?_, hSLower, ?_, hDeltaLeOne, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ hOneLeHT (by norm_num)
      linarith
    · rw [hS₁]; norm_num at hTLarge ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans hSLower
    · rw [hS₁, hOneLePairDegree, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hInvTLeNegRpow (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ hOneLeHT (by omega)).trans hy.scale9.lambdaLe
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeQ1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hQ1LeQ : (q₁ : ℝ) ≤ q := by nlinarith [hy.qBound2]
  have hlq : Real.log q ≤ Θ := hy.qCondition
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQ1Le : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) hQ1LeQ
  have hLogQ1Nonneg : 0 ≤ Real.log q₁ := Real.log_nonneg hOneLeQ1
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have hLogProdLe : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq hLogQNonneg (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (hLogQ1Le.trans hlq) hLogQ1Nonneg (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have hTenCast : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have hLogThetaDivDeltaBound : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [hOneLePairDegree]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [hOneLePairDegree, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have hLogTLeTheta : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have hThetaSqLarge : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hThetaLeSq : Θ ≤ Θ ^ 2 := by nlinarith
  have hThetaPowFour : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hThetaSqLarge (by positivity)
  have hTenPowLe : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have hThetaPowFive : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left hTenPowLe (by positivity)
  have hR : R ≤ Θ := hy.hRLeTheta2
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.hDepthLe4
  have hTSqLarge : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) hTLarge 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have hLogSLe : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ hOneLeHT
  have hProdNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have hS1PowNonneg : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left hLogSLe hS1PowNonneg
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have hTSevenLe : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have hPowFourLe : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) hTSqLe 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ hOneLeHT (by norm_num)
  have hPowFiveLarge : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have hPowFourNonneg : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have hSSplit : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have hSplitLe : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hPowFiveLarge hPowFourNonneg
  have hErrorLe : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hDLe : D ≤ S / 10 ^ 9 := by linarith
  have hTransfer := TransferCertificate.pathApprox_changeModulus (q := fun _ : σ₀ × Fin (r + 1) => q) hParams (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) hLogProdLe hRS
    hRK hDLe Y.rat
  have hResult := TransferCertificate.smul_compatibility hParams 10 (by rw [hTenCast, hS₁]; linarith) hRK hErrorLe hTransfer
  unfold rescaledModulusChange
  refine pathApprox_mono hResult ?_ ?_ ?_
  · have hRpowCast : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [hTenCast, hRpowCast]; linarith
  · have hTNineLePow : sc.T ^ 9 ≤ sc.T ^ c := hTPowLeTPowC 9 (by omega)
    have hTSevenNonneg : 0 ≤ sc.T ^ 7 := by positivity
    have hTNineSplit : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have hScaledTSevenLe : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hTSqLarge hTSevenNonneg
    rw [hTenCast]; linarith
  · rw [hTenCast, hθ, hOneLePairDegree]
    linarith

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
