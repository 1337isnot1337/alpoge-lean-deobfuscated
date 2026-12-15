/- Reading edition
For any profile within the given bounds, shows approximations exist modulo every Q in a
logarithmic window and constructs a well behaved approximation modulo sufficiently large
q.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.M.ModulusChangeForCappedStacks

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox.ProfileApproximants

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

theorem band_profile_approx_exist (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ),
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ P : WeightSystem, P.withinBounds m (-(kl : ℤ)) logTwoSteps →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : CellStableFamily w sc q (P.toBoundedStep h η), CellApproximationBounds ζ := by
  obtain ⟨ceMin3, hce⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_good_modulus hH
  refine ⟨ceMin3, fun ce hCeLower => ?_⟩
  obtain ⟨cS, hCSpec⟩ := hce ce hCeLower
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl logTwoSteps N R hS P hP => ?_⟩
  have hCSLe : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have eta_le_one_div_fifty := hS.eta_le_one_div_fifty
  have hε := hS.ε_pos
  have hε' := hS.epsBound
  have hΘ := hS.theta_ge_hundred
  have hScaleSpec := hS.hInvEpsLeTheta
  have hInvEtaLeTheta2 := hS.hInvEtaLeTheta
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.hThetaPowBound
  have hThetaCubeEq : Θ ^ 3 = Θ * Θ * Θ := by ring
  have hHundredThetaLeThetaSq : 100 * Θ ≤ Θ * Θ := by nlinarith
  have hHundredLe6 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have hHundredLeT : 100 ≤ sc.T := by nlinarith
  have hTPos : 0 < sc.T := by linarith
  have hTenLeInvEps : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have hLogInvEpsLeTheta : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hExpEtaLeExpOne : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hExpLe7 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hExpLt : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have hKTwoEtaLtLogTwoAddEta : (logTwoSteps : ℝ) * η < Real.log 2 + η := by
    have h1 : (logTwoSteps : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.hKTwoEq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hKlEtaLtLogInvEpsAddEta : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.kl_eq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hKTwoLe : (logTwoSteps : ℝ) ≤ Θ + 1 := by
    have h1 : (logTwoSteps : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.hKTwoEq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogTwoLtOne.le hInvEtaLeTheta2 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have hKlLe : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.kl_eq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogInvEpsLeTheta hInvEtaLeTheta2 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have hFloorEightDivEpsNeZero : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, hQZeroPrime, hLtQ, hQZeroLeTwiceFloor⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ hFloorEightDivEpsNeZero
  have hEightLe2 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast hLtQ
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have hQLeSixteen : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast hQZeroLeTwiceFloor
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have hQLeT3 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := hCSpec c hCSLe B x w sc h η m (-(kl : ℤ)) (logTwoSteps : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.scale9 hS.prime_power_scale_of_bounds hη eta_le_one_div_fifty
    (by omega) hQZeroPrime hQLeT3
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul hEightLe2 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left hExpLt.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul hScaleSpec (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.hGridInvBetaLeTau
      simp only [baseGrid2] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.mLeN le_rfl le_rfl
  obtain ⟨hAgreeUpper, hcell⟩ := hSup P hP
  refine ⟨fun Q hQNonneg hQLower hQBound => @hAgreeUpper Q hQNonneg hQLower hQBound, fun q hqPos hqLower hTwoLe => @hcell q hqPos ?_ hTwoLe⟩
  have hSixteenDivEpsPos : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos hSixteenDivEpsPos m) (pow_pos hTPos cS)
  have h1 := Real.log_le_log hpos hqLower
  rw [Real.log_mul (pow_pos hSixteenDivEpsPos m).ne' (pow_pos hTPos cS).ne', Real.log_pow, Real.log_pow] at h1
  have hQZeroCastPos : (0 : ℝ) < q₀ := by exact_mod_cast hQZeroPrime.pos
  have hlq := Real.log_le_log hQZeroCastPos hQLeSixteen
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end ZetaTheory.Base.RescaledBox.ProfileApproximants
