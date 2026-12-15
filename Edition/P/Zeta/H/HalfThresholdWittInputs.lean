/- Reading edition
Establishes the Witt polynomial input conditions for the half-threshold lift with
parameters R + Θ^C, D + T^c, and o + T⁻⁰·⁹.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

set_option maxHeartbeats 800000 in
theorem witt_polynomial_inputs_of_band_approximant (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    HasUniformPathApproximation (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y) (R + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 4, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTGeOne : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have hThetaGeOne : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have hThetaPowLeT : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hThetaGeOne hk).trans hy.step.pow_le
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 hc1
  have hThetaFourthLeT : Θ ^ 4 ≤ sc.T := hThetaPowLeT 4 (by omega)
  have hTPowLeTPowC : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ hTGeOne hk
  have hh : sc.T ≤ h := by
    have := hy.scale9.hPowLeH
    exact (by simpa using hTPowLeTPowC 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have hHGeOne : (1 : ℝ) ≤ h := by linarith
  have hHTGeHundred : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have hHTGeOne : (1 : ℝ) ≤ h * sc.T := by linarith
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    refine le_trans ?_ hy.step.hT
    exact Real.log_le_log (by linarith) (by nlinarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 30 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 30 with hOneLePairDegree
  have hTNegRpowPos : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hInvTLeNegRpow : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
  have hHundredPowLeHTPow : (100 : ℝ) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by norm_num) hHTGeHundred 8
  have hBillionHTLeS : 10 ^ 9 * (h * sc.T) ≤ S := by
    rw [hS, pow_succ]; nlinarith
  have hThirtyTPowLeS : (30 * sc.T) ^ 8 ≤ S := by
    have h1 : (30 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 8
    have h2 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ hHTGeOne (by norm_num)
    linarith
  have hHundredPowFiveLeT : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (hThetaPowLeT 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have hScaleSpec : ApproxRegime S S₁ δ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (h * sc.T) ^ 8 := one_le_pow₀ hHTGeOne
      nlinarith
    · rw [hS₁]; nlinarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      have h2 : S₁ ≤ S₁ ^ 8 := le_self_pow₀ h1 (by norm_num)
      exact h2.trans hThirtyTPowLeS
    · exact hThirtyTPowLeS
    · rw [hS₁, hOneLePairDegree, one_div, mul_inv]
      have : (30 : ℝ)⁻¹ * sc.T⁻¹ ≤ (30 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hInvTLeNegRpow (by norm_num)
      linarith
    · rw [hOneLePairDegree]
      have : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hTGeOne (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ hHTGeOne (by omega)).trans hy.scale9.lambdaLe
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQTwoGeOne : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hTGeOne
  have hQTwoLeQ : (q₂ : ℝ) ≤ q := by nlinarith [hy.hQTwoScale]
  have hlq : Real.log q ≤ Θ := hy.qCondition
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQTwoLeLogQ : Real.log q₂ ≤ Real.log q := Real.log_le_log (by linarith) hQTwoLeQ
  have hLogQTwoNonneg : 0 ≤ Real.log q₂ := Real.log_nonneg hQTwoGeOne
  have hM : (Fintype.card σ : ℝ) ≤ Θ := hy.step.names
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hLogProductBound : Real.log ((∏ _α : σ, (q : ℝ)) * ∏ _α : σ, (q₂ : ℝ)) ≤ (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hM hlq hLogQNonneg (by linarith)
    have h2 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ Θ * Θ :=
      mul_le_mul hM (hLogQTwoLeLogQ.trans hlq) hLogQTwoNonneg (by linarith)
    nlinarith
  have hθ : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have hLogThetaDivDeltaBound : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [hOneLePairDegree]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [hOneLePairDegree, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 30) ≥ sc.T ^ 3 * (sc.T⁻¹ / 30) := by
        have : sc.T⁻¹ / 30 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 30 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 30) = sc.T * sc.T / 30 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by linarith
  have hK : 200 * (((1 / 2 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 20 ≤ Θ ^ 4 := by
    rw [hθ]
    have h1 : 0 ≤ 1000 * Θ := by linarith
    have h2 : 1000 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 1000 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 200 * ((1 : ℝ) / 2 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        1000 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    have h4 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    nlinarith
  have hR : R ≤ Θ := hy.rLeTheta
  have hsplit := PrimePowerApproximation.pathApprox_thresholdLift (q := fun _ : σ => q) (q' := fun _ : σ => q₂) hScaleSpec (1 / 2)
    (by rw [hθ, hS₁]; linarith) (s := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) hLogProductBound
    (by rw [hS₁]; linarith)
    (by rw [hS₁]; linarith)
    (by
      have : D ≤ h * sc.T := hy.hDLe15
      rw [le_div_iff₀ (by norm_num)]; nlinarith)
    Y.rat
  refine pathApprox_mono hsplit ?_ ?_ ?_
  · have : Θ ^ (4 : ℝ) = Θ ^ 4 := by exact_mod_cast Real.rpow_natCast Θ 4
    rw [this]; linarith
  · have hLogSLeNineTheta : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    have hScaledSPowNonneg : 0 ≤ 20 * S₁ ^ 6 := by positivity
    have h1 : 20 * S₁ ^ 6 * Real.log S ≤ 20 * S₁ ^ 6 * (9 * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) hScaledSPowNonneg
    have h2 : 20 * S₁ ^ 6 * (9 * sc.T) = 131220000000 * sc.T ^ 7 := by rw [hS₁]; ring
    have h3 : (10 : ℝ) ^ 12 ≤ sc.T ^ 6 := by
      calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
        _ ≤ sc.T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    have h4 : sc.T ^ 13 ≤ sc.T ^ c := hTPowLeTPowC 13 (by omega)
    have h5 : sc.T ^ 13 = sc.T ^ 7 * sc.T ^ 6 := by ring
    have h7 : 0 ≤ sc.T ^ 7 := by positivity
    nlinarith
  · rw [hθ, hOneLePairDegree]
    nlinarith

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
