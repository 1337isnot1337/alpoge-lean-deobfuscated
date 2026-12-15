/- Reading edition
Derives scale bounds and obtains admissible approximants and vanishing weights for bounded
profiles under distinct upper bounds on the logarithm of the modulus.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.L.LogGridStepProfiles

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage.StageProfileExistence

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem stage_scale_and_profile_existence (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    PrimePowerApproximation.isAdmissible2 sc ∧ ∀ P : WeightSystem, P.withinBounds r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : CellStableFamily w sc Q (P.toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have hLargeC : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em hY
  have hS := hY.scale9
  have hSt := hY.step
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hS.hPowLeH
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hEtaPos := hSt.hEtaPos7
  have hEtaLe := hSt.scaleEta_pos_le_one
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := hEtaLe.trans (by norm_num)
  have hThetaLower := hSt.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hSt.pow_le
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeT
  have hThetaLeQuarterT : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hThetaLeRootT : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeT
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have hTRpowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.hKZeroNonpos
  have hYBound := hY.scaled_bound_le
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) hYBound
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hEtaPos)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with hKEq
  have hKIntEq : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.hKZeroNonpos; omega)
  have hKRealEq : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [hKIntEq]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have hKEtaLe : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [hKRealEq, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil hEtaPos]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have hExpEtaMulSubLeOne : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hExpEtaUpper : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact hExpEtaMulSubLeOne
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have hExpKEtaLe : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr hKEtaLe
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right hExpEtaUpper (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have hLogThetaLe : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hEtaInvLeTheta : η⁻¹ ≤ Θ := hSt.eta
  have hLogTwoLe : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hKLeT : (K : ℝ) ≤ sc.T := by
    have hNegKZeroLe : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ hEtaPos]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [hKRealEq]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul hLogTwoLe hEtaInvLeTheta (inv_nonneg.mpr hEtaPos.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul hLogThetaLe hEtaInvLeTheta (inv_nonneg.mpr hEtaPos.le) (by linarith)
    linarith
  have hBetaPos : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos hhPos (Real.exp_pos _)
  let grid : ExtendedGridPoint := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, hBetaPos, hEtaPos, hEtaLeOneFiftieth⟩
  have hBetaLeH : grid.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ hEtaPos.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right hhPos.le h1
  have hHLeBetaTheta : h ≤ grid.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left hYBound hBetaPos.le
  have hHLeBetaT : h ≤ grid.β * sc.T := hHLeBetaTheta.trans (mul_le_mul_of_nonneg_left (by linarith) hBetaPos.le)
  have hTPowLeBeta : sc.T ^ cF ≤ grid.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ hOneLeT (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ grid.β * sc.T := (h1.trans hS.hPowLeH).trans hHLeBetaT
    exact le_of_mul_le_mul_right h2 hTPos
  have hOneLeBetaT4 : (1 : ℝ) ≤ grid.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hOneLeT).trans hTPowLeBeta) hOneLeT
  have hBetaTLeHT : grid.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hBetaLeH hTPos.le
  have hBetaTPowLe : ∀ n : ℕ, n ≤ c → (grid.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) hBetaTLeHT n).trans (pow_le_pow_right₀ hOneLeHT hn)
  have hW : GridParameters cF sc grid sc.T := by
    refine ⟨hKLeT, hExpKEtaLe.trans (by linarith), hTPowLeBeta, (hBetaTPowLe cF (by omega)).trans hS.lamLower,
      (hBetaTPowLe cF (by omega)).trans hS.lambdaLe, hS.lowerBound4, ?_, hS.tauLe⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (grid.β * sc.T) ^ cF ≤ sc.G := (hBetaTPowLe cF (by omega)).trans hS.scaleCondition
  have hτ : grid.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ grid.β := by rw [← div_eq_mul_inv, div_le_iff₀ hTPos]; exact hHLeBetaT
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.tauLower
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have hWithinBoundsAux : ∀ P : WeightSystem, P.withinBounds r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η)) := by
    intro P hP Q _ hQ hQLowerBound2
    have hShiftBounds : (P.shift (-k₀)).withinBounds r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k hIndexBound => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) hIndexBound
      constructor <;> omega
    have hst : (P.shift (-k₀)).toBoundedStep (h * Real.exp ((k₀ : ℝ) * η)) η = P.toBoundedStep h η := by
      rw [← WeightSystem.toBoundedStep_rescale_eq_shift P hBetaPos hEtaPos (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : grid.IsBandConstant (P.toBoundedStep h η) := by
      have h1 := WeightSystem.toBoundedStep_adapted hShiftBounds grid le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from hKIntEq.ge)
      rwa [show grid.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show grid.η = η from rfl, hst] at h1
    have hPWithinBounds : P.withinBounds sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have hBoundedStepLeOne : ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
      intro j μ; unfold WeightSystem.toBoundedStep; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.seven_le_Y]) _
    have hScaledYPowLeQ : sc.Y ^ sc.n * (grid.β * sc.T) ^ cF ≤ Q := by
      have h1 : (grid.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (grid.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) hBetaTLeHT _) (pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeH) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hcF
      have h2 : sc.Y ^ sc.n * (grid.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((grid.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 hYPowNonneg
          _ ≤ q₁ := hY.qOneLower
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc grid hW hG hS.eEq hτ (P.toBoundedStep h η) Q (WeightSystem.toBoundedStep_isBounded hPWithinBounds h η) hon hBoundedStepLeOne hScaledYPowLeQ hQLowerBound2
  have hApproximationSpec : PrimePowerApproximation.isAdmissible2 sc := by
    refine ⟨?_, hSt.hSymm.trans hThetaLeRootT, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta hLargeC
        _ ≤ sc.T := hThetaPowLeT
    · rw [hS.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hce)
  refine ⟨hApproximationSpec, fun P hP => ⟨fun Q _ hQ hQLowerBound2 => ?_, fun Q _ hQ hQLowerBound2 => hWithinBoundsAux P hP Q hQ (hQLowerBound2.trans hTRpowLeT)⟩⟩
  obtain ⟨J⟩ := hWithinBoundsAux P hP Q hQ (hQLowerBound2.trans (hThetaLeQuarterT.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := ZetaTheory.PrimePowerApproximation.exists_regular_of_approximant hApproximationSpec (hQLowerBound2.trans hThetaLeRootT) J
  exact ⟨ζ, hζ⟩

end ZetaTheory.DefectVanishesOn.RescaledModulusStage.StageProfileExistence
