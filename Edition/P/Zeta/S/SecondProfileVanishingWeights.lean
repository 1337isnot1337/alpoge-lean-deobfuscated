/- Reading edition
Uses the half-threshold stage hypotheses to obtain vanishing weights for every
second-family profile at each nonzero modulus between q3 and q.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.B.BoundedStepLogarithmicBands

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.SecondProfileWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem exists_second_profile_weights (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → WeightSystem) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.VanishingWeights sc Q ((b α).toBoundedStep h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em hy α Q _ hQPos2 hQq
  have hS := hy.scale9
  have hst := hy.step
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hη : 0 < η := hst.hEtaPos7
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := by linarith [hst.scaleEta_pos_le_one]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hTPos c) hS.hPowLeH
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hΘ : 100 ≤ Θ := hst.ge
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have hThetaCubeEq : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have hHundredThetaLeSq : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have hHundredThetaSqLeCube : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hThetaLeT : Θ ≤ sc.T := by nlinarith
  have hKZeroCastNonpos : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.hKZeroNonpos
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.bounds5 α
  obtain ⟨hsr, hIntervalAux, hOn, -⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties (b α) hb hh hη hEtaLeOneFiftieth
  set g := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη hEtaLeOneFiftieth k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have hExpKZeroEtaLeOne : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hKZeroCastNonpos hη.le)
      _ = 1 := Real.exp_zero
  have hOneLeExpKZeroEtaTheta : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.scaled_bound_le (Real.exp_pos _).le
  have hBetaPos : 0 < g.β := g.betaPos
  have hBetaLeH : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left hExpKZeroEtaLeOne hh.le
      _ = h := mul_one h
  have hHLeBetaTheta : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left hOneLeExpKZeroEtaTheta hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have hHLeTBeta : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := hHLeBetaTheta
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hThetaLeT hBetaPos.le
      _ = sc.T * g.β := mul_comm _ _
  have hBetaTLeHT : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hBetaLeH hTPos.le
  have hBetaTPowLeHTPow : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) hBetaTLeHT cF).trans (pow_le_pow_right₀ hOneLeHT (by omega))
  have hKOneNonneg4 : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have hKDiffNonneg : 0 ≤ k₁ - k₀ := by have := hy.hKZeroNonpos; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg hKDiffNonneg
    exact_mod_cast h1
  have hKOneLt : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have hLogTwoLtNineTenths := Real.log_two_lt_d9
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKOneLeThetaAddOne : (k₁ : ℝ) ≤ Θ + 1 := by
    have hLogTwoDivEtaLeInv : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have hKOneEtaLeOne : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right hKOneLt hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.scaleEta_pos_le_one]
  have hNegKZeroEtaLeTheta : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.scaled_bound_le]
  have hNegKZeroLeThetaSq : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hNegKZeroEtaLeTheta (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have hKLeT : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have hExpKEtaLeT : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 hKOneEtaLeOne
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.scaled_bound_le (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have hTPowLeBeta : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left hThetaLeT (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
        _ ≤ h := hS.hPowLeH
        _ ≤ g.β * Θ := hHLeBetaTheta
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : GridParameters cF sc g sc.T := by
    refine ⟨hKLeT, hExpKEtaLeT, hTPowLeBeta, hBetaTPowLeHTPow.trans hS.lamLower, hBetaTPowLeHTPow.trans hS.lambdaLe, hS.lowerBound4, ?_, hS.tauLe⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.tauLower
    rw [inv_eq_one_div, div_le_iff₀ hBetaPos]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left hHLeTBeta (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have hRegularAtN : IsDecreasingProfile sc.n ((b α).toBoundedStep h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨memberS, hPBound⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    have hLoLeY : sc.lo ≤ sc.Y := ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
    have hLoNonneg : 0 ≤ sc.lo := le_trans (by positivity) hS.lamLower
    exact pow_nonneg (hLoNonneg.trans hLoLeY) _
  have hYPowMulBetaTPowLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left hBetaTPowLeHTPow hY).trans (hy.hQLower14.trans hQPos2)
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hLogQLeT : Real.log Q ≤ sc.T :=
    ((Real.log_le_log hQPos hQq).trans hy.qCondition).trans hThetaLeT
  exact hF w sc g hW (hBetaTPowLeHTPow.trans hS.scaleCondition) hS.eEq hτ ((b α).toBoundedStep h η) Q hRegularAtN hOn hIntervalAux hYPowMulBetaTPowLeQ hLogQLeT

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.SecondProfileWeights
